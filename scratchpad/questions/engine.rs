//! The engine: built once from plain functions, it answers questions.
//!
//! A piece is an opaque handle: a kind, which is a number the engine
//! gives each type of piece, and a place in the store of that kind. A
//! rule is a function; the kinds of its parameters say when it applies
//! and its return type says what it answers. `ask` picks the rule by the
//! kinds of the pieces asked about, keeps the answer, cuts a cycle,
//! waits where a piece is an unknown not solved yet, and takes back
//! what a tried question did where it does not hold. A rule changes
//! nothing but through `make` (a store grows) and `solve` (an unknown
//! is solved, and the engine notes it to take it back).

use std::any::{Any, TypeId};
use std::cell::{Cell, RefCell, UnsafeCell};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::mem::MaybeUninit;

// ---------------------------------------------------------------- hashing
#[derive(Default)]
pub struct Mix(u64);
impl Mix {
    #[inline]
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}
impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
    }
    fn write_u64(&mut self, word: u64) {
        self.add(word);
    }
    fn write_u32(&mut self, word: u32) {
        self.add(word as u64);
    }
    fn write_u16(&mut self, word: u16) {
        self.add(word as u64);
    }
    fn write_usize(&mut self, word: usize) {
        self.add(word as u64);
    }
}
pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

// ---------------------------------------------------------------- pieces
/// A piece: its kind and its place in the store of the kind.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Piece(u64);

const UNKNOWN: u16 = 0;
const WILD: u16 = u16::MAX - 1;
const KNOWN: u16 = u16::MAX - 2;
const NONE: u16 = u16::MAX;

impl Piece {
    pub const NONE: Piece = Piece(u64::MAX);
    #[inline]
    fn new(kind: u16, at: u32) -> Self {
        Piece((kind as u64) << 32 | at as u64)
    }
    #[inline]
    fn kind(self) -> u16 {
        (self.0 >> 32) as u16
    }
    #[inline]
    fn at(self) -> u32 {
        self.0 as u32
    }
}

/// What a kind of piece is of, for what a question must cover.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    Term,
    Value,
    Other,
}

/// A type of piece.
pub trait Kind: 'static {
    const NAME: &'static str;
    const CLASS: Class;
}

/// An unknown: the one kind the engine knows, since a question about
/// one that is not solved waits.
pub struct Unknown(pub u32);
impl Kind for Unknown {
    const NAME: &'static str = "Unknown";
    const CLASS: Class = Class::Value;
}

/// A piece of a kind with its handle: what a rule that hands the piece
/// on takes in place of the piece alone.
pub struct Entry<K> {
    pub piece: Piece,
    value: K,
}
impl<K> std::ops::Deref for Entry<K> {
    type Target = K;
    fn deref(&self) -> &K {
        &self.value
    }
}

/// Any piece that is no unknown: what a rule takes that decides by the
/// piece being of no kind another rule names. A rule that only hands a
/// piece on takes a `Piece`, which an unknown is too.
#[repr(transparent)]
pub struct Known(pub Piece);

const CHUNK: usize = 1 << 12;

/// The pieces of one kind. A piece never moves, so a rule keeps reading
/// one while others are made.
struct Pieces<K> {
    chunks: Vec<Box<[MaybeUninit<Entry<K>>]>>,
    count: usize,
}

impl<K> Pieces<K> {
    fn push(&mut self, kind: u16, value: K) -> Piece {
        if self.count == self.chunks.len() * CHUNK {
            let mut chunk = Vec::with_capacity(CHUNK);
            chunk.resize_with(CHUNK, MaybeUninit::uninit);
            self.chunks.push(chunk.into_boxed_slice());
        }
        let piece = Piece::new(kind, self.count as u32);
        self.chunks[self.count / CHUNK][self.count % CHUNK].write(Entry { piece, value });
        self.count += 1;
        piece
    }
    #[inline]
    unsafe fn get(&self, at: u32) -> &Entry<K> {
        unsafe { self.chunks[at as usize / CHUNK][at as usize % CHUNK].assume_init_ref() }
    }
}

impl<K> Drop for Pieces<K> {
    fn drop(&mut self) {
        for at in 0..self.count {
            unsafe { self.chunks[at / CHUNK][at % CHUNK].assume_init_drop() }
        }
    }
}

struct Store {
    pieces: Box<dyn Any>,
    typed: *mut (),
    name: &'static str,
    class: Class,
}

// ---------------------------------------------------------------- answers
/// Why a question has no answer.
#[derive(Clone, Debug, PartialEq)]
pub enum Stop {
    /// The program is wrong.
    Wrong(&'static str),
    /// It waits on an unknown.
    Waits(u32),
    /// The question was asked inside its own answer.
    Cycle,
    /// No rule answers it for pieces of these kinds.
    NoRule(&'static str, Vec<&'static str>),
    /// Two rules answer it and neither is the more specific.
    Ambiguous(&'static str),
    /// A limit was reached: the engine says it stopped.
    TooDeep,
}
pub type Got<T> = Result<T, Stop>;

/// What a question must have a rule for, checked where the engine is
/// built.
#[derive(Clone, Copy, Debug)]
pub enum Cover {
    /// Every kind of a class, as the first piece.
    Each(Class),
    /// Every kind of a class against itself, as the first two pieces,
    /// by a rule that names the kind: none that takes any piece.
    Pair(Class),
}

/// A type of answer: asking for one is the question.
pub trait Answer: Clone + 'static {
    const NAME: &'static str;
    /// Whether what its rule solved is taken back where the answer does
    /// not hold.
    const TRIED: bool = false;
    const COVERS: &'static [Cover] = &[];
    fn holds(&self) -> bool {
        true
    }
}

/// What a rule may return.
pub trait IntoGot<T> {
    fn into_got(self) -> Got<T>;
}
impl<T: Answer> IntoGot<T> for T {
    fn into_got(self) -> Got<T> {
        Ok(self)
    }
}
impl<T: Answer> IntoGot<T> for Got<T> {
    fn into_got(self) -> Got<T> {
        self
    }
}

/// What a question is about: one to three pieces.
pub struct About([Piece; 3]);
impl From<Piece> for About {
    fn from(piece: Piece) -> Self {
        About([piece, Piece::NONE, Piece::NONE])
    }
}
impl From<(Piece, Piece)> for About {
    fn from((first, second): (Piece, Piece)) -> Self {
        About([first, second, Piece::NONE])
    }
}
impl From<(Piece, Piece, Piece)> for About {
    fn from((first, second, third): (Piece, Piece, Piece)) -> Self {
        About([first, second, third])
    }
}

enum Kept<T> {
    InWork,
    Is(T),
}

struct Rule<T> {
    name: &'static str,
    pattern: [u16; 3],
    run: Box<dyn Fn(Ask, &[Piece; 3]) -> Got<T>>,
}

struct Question<T> {
    index: u16,
    rules: Vec<Rule<T>>,
    resolved: RefCell<Map<[u16; 3], Result<u32, bool>>>,
    kept: RefCell<Map<[Piece; 3], Kept<T>>>,
}

trait Table {
    fn forget(&self, about: &[Piece; 3]);
    fn typed(&self) -> *const ();
    fn faults(&self, engine: &Engine) -> Vec<String>;
}

/// Whether a place of a pattern takes a piece of a kind.
fn covers(wanted: u16, kind: u16) -> bool {
    wanted == kind || (wanted == WILD && kind != NONE) || (wanted == KNOWN && kind != NONE && kind != UNKNOWN)
}

/// How much a pattern names: a kind more than any known piece, and
/// that more than any piece.
fn specific(pattern: &[u16; 3]) -> usize {
    pattern.iter().map(|kind| match *kind { WILD | NONE => 0, KNOWN => 1, _ => 2 }).sum()
}

fn matches(pattern: &[u16; 3], kinds: &[u16; 3]) -> bool {
    pattern.iter().zip(kinds).all(|(wanted, kind)| covers(*wanted, *kind))
}

/// Whether the first place takes strictly more than the second.
fn wider(first: u16, second: u16) -> bool {
    (first == WILD && second != WILD) || (first == KNOWN && second != WILD && second != KNOWN)
}

impl<T: Answer> Question<T> {
    /// The rule of some kinds: the one that names the most of them.
    fn resolve(&self, kinds: [u16; 3]) -> Result<u32, bool> {
        if let Some(found) = self.resolved.borrow().get(&kinds) {
            return *found;
        }
        let mut best: Option<(usize, u32)> = None;
        let mut tied = false;
        for (at, rule) in self.rules.iter().enumerate() {
            if !matches(&rule.pattern, &kinds) {
                continue;
            }
            let named = specific(&rule.pattern);
            match best {
                Some((most, _)) if most > named => {}
                Some((most, _)) if most == named => tied = true,
                _ => {
                    best = Some((named, at as u32));
                    tied = false;
                }
            }
        }
        let found = match best {
            Some((_, rule)) if !tied => Ok(rule),
            Some(_) => Err(true),
            None => Err(false),
        };
        self.resolved.borrow_mut().insert(kinds, found);
        found
    }
}

impl<T: Answer> Table for Question<T> {
    fn forget(&self, about: &[Piece; 3]) {
        self.kept.borrow_mut().remove(about);
    }
    fn typed(&self) -> *const () {
        self as *const Self as *const ()
    }
    fn faults(&self, engine: &Engine) -> Vec<String> {
        let mut faults = Vec::new();
        let name = |kind: u16| match kind {
            WILD => "any",
            KNOWN => "known",
            NONE => "-",
            kind => engine.stores()[kind as usize].name,
        };
        let shown = |pattern: &[u16; 3]| {
            let names: Vec<&str> = pattern.iter().filter(|kind| **kind != NONE).map(|kind| name(*kind)).collect();
            format!("{}({})", T::NAME, names.join(", "))
        };
        for (at, rule) in self.rules.iter().enumerate() {
            for other in &self.rules[at + 1..] {
                if rule.pattern == other.pattern {
                    faults.push(format!("`{}` and `{}` both answer {}", rule.name, other.name, shown(&rule.pattern)));
                    continue;
                }
                // two rules that both apply to some pieces, neither the
                // more specific: a rule of exactly those pieces decides
                let pairs = || rule.pattern.iter().zip(&other.pattern);
                let overlap = pairs().all(|(a, b)| a == b || wider(*a, *b) && covers(*a, *b) || wider(*b, *a) && covers(*b, *a));
                let first_wider = pairs().any(|(a, b)| wider(*a, *b));
                let second_wider = pairs().any(|(a, b)| wider(*b, *a));
                if overlap && first_wider && second_wider {
                    let mut meet = rule.pattern;
                    for (kind, other) in meet.iter_mut().zip(&other.pattern) {
                        if wider(*kind, *other) {
                            *kind = *other;
                        }
                    }
                    if !self.rules.iter().any(|rule| rule.pattern == meet) {
                        faults.push(format!("`{}` and `{}` both answer {}, and no rule decides it", rule.name, other.name, shown(&meet)));
                    }
                }
            }
        }
        for cover in T::COVERS {
            for (kind, store) in engine.stores().iter().enumerate() {
                let kind = kind as u16;
                match *cover {
                    Cover::Each(class) if store.class == class => {
                        if !self.rules.iter().any(|rule| covers(rule.pattern[0], kind)) {
                            faults.push(format!("no rule answers {} of a {}", T::NAME, store.name));
                        }
                    }
                    Cover::Pair(class) if store.class == class => {
                        if !self.rules.iter().any(|rule| rule.pattern[0] == kind && covers(rule.pattern[1], kind)) {
                            faults.push(format!("no rule answers {} of two {}", T::NAME, store.name));
                        }
                    }
                    _ => {}
                }
            }
        }
        faults
    }
}

// ---------------------------------------------------------------- engine
/// A place to go back to: what was kept and what was solved since.
#[derive(Clone, Copy)]
pub struct Mark {
    kept: usize,
    solved: usize,
}

pub struct Engine {
    kinds: RefCell<Map<TypeId, u16>>,
    stores: UnsafeCell<Vec<Store>>,
    questions: Vec<(TypeId, usize)>,
    tables: Vec<Box<dyn Table>>,
    typed: Vec<*const ()>,
    interned: RefCell<Map<TypeId, Box<dyn Any>>>,
    log: RefCell<Vec<(u16, [Piece; 3])>>,
    solutions: RefCell<Vec<Option<Piece>>>,
    trail: RefCell<Vec<u32>>,
    depth: Cell<u32>,
    solves: Cell<u64>,
    pub asked: Cell<u64>,
    pub ran: Cell<u64>,
}

/// What a rule asks the engine through.
#[derive(Clone, Copy)]
pub struct Ask<'e>(&'e Engine);

const DEEPEST: u32 = 20_000;

impl Engine {
    /// The engine of some rules.
    ///
    /// # Panics
    ///
    /// Where two rules answer one question of the same pieces and none
    /// decides between them, or a question does not cover what it says
    /// it covers: with every such fault.
    pub fn new<M>(rules: impl Rules<M>) -> Self {
        let mut engine = Engine {
            kinds: RefCell::default(),
            stores: UnsafeCell::new(Vec::new()),
            questions: Vec::new(),
            tables: Vec::new(),
            typed: Vec::new(),
            interned: RefCell::default(),
            log: RefCell::default(),
            solutions: RefCell::default(),
            trail: RefCell::default(),
            depth: Cell::new(0),
            solves: Cell::new(0),
            asked: Cell::new(0),
            ran: Cell::new(0),
        };
        assert_eq!(engine.kind::<Unknown>(), UNKNOWN);
        let mut build = Build { engine: &mut engine, pending: Vec::new() };
        rules.install(&mut build);
        let pending = build.pending;
        for add in pending {
            add(&mut engine);
        }
        let faults: Vec<String> = engine.tables.iter().flat_map(|table| table.faults(&engine)).collect();
        assert!(faults.is_empty(), "the rules do not make an engine:\n  {}", faults.join("\n  "));
        engine
    }

    fn stores(&self) -> &Vec<Store> {
        unsafe { &*self.stores.get() }
    }

    /// The number of a kind, given where it is first met.
    fn kind<K: Kind>(&self) -> u16 {
        let key = TypeId::of::<K>();
        if let Some(kind) = self.kinds.borrow().get(&key) {
            return *kind;
        }
        let stores = unsafe { &mut *self.stores.get() };
        let mut pieces: Box<Pieces<K>> = Box::new(Pieces { chunks: Vec::new(), count: 0 });
        let typed = &mut *pieces as *mut Pieces<K> as *mut ();
        stores.push(Store { pieces, typed, name: K::NAME, class: K::CLASS });
        let kind = (stores.len() - 1) as u16;
        self.kinds.borrow_mut().insert(key, kind);
        kind
    }

    #[inline]
    unsafe fn pieces<K: Kind>(&self, kind: u16) -> &mut Pieces<K> {
        unsafe { &mut *(self.stores()[kind as usize].typed as *mut Pieces<K>) }
    }

    /// A piece made.
    pub fn make<K: Kind>(&self, piece: K) -> Piece {
        let kind = self.kind::<K>();
        unsafe { self.pieces::<K>(kind) }.push(kind, piece)
    }

    /// A piece made once: the same piece for the same content.
    pub fn intern<K: Kind + Hash + Eq + Clone>(&self, piece: K) -> Piece {
        let mut interned = self.interned.borrow_mut();
        let known = interned.entry(TypeId::of::<K>()).or_insert_with(|| Box::new(Map::<K, Piece>::default()));
        let known = known.downcast_mut::<Map<K, Piece>>().expect("the map of the kind");
        if let Some(found) = known.get(&piece) {
            return *found;
        }
        let made = self.make(piece.clone());
        known.insert(piece, made);
        made
    }

    /// The piece, where it is of this kind.
    pub fn get<K: Kind>(&self, piece: Piece) -> Option<&K> {
        let piece = self.forced(piece);
        (piece.kind() != NONE && self.kinds.borrow().get(&TypeId::of::<K>()) == Some(&piece.kind()))
            .then(|| unsafe { &self.pieces::<K>(piece.kind()).get(piece.at()).value })
    }

    /// A new unknown.
    pub fn fresh(&self) -> Piece {
        let mut solutions = self.solutions.borrow_mut();
        solutions.push(None);
        self.make(Unknown((solutions.len() - 1) as u32))
    }

    /// The piece, or what it was solved to where it is an unknown.
    #[inline]
    pub fn forced(&self, mut piece: Piece) -> Piece {
        while piece.kind() == UNKNOWN {
            let unknown = unsafe { self.pieces::<Unknown>(UNKNOWN).get(piece.at()) }.value.0;
            match self.solutions.borrow()[unknown as usize] {
                Some(solution) => piece = solution,
                None => break,
            }
        }
        piece
    }

    fn solve(&self, unknown: &Unknown, to: Piece) {
        let mut solutions = self.solutions.borrow_mut();
        assert!(solutions[unknown.0 as usize].is_none(), "an unknown is solved once");
        solutions[unknown.0 as usize] = Some(to);
        self.solves.set(self.solves.get() + 1);
        self.trail.borrow_mut().push(unknown.0);
    }

    pub fn mark(&self) -> Mark {
        Mark { kept: self.log.borrow().len(), solved: self.trail.borrow().len() }
    }

    /// Takes back what was kept and what was solved since a mark.
    pub fn back(&self, mark: Mark) {
        let undone: Vec<(u16, [Piece; 3])> = self.log.borrow_mut().drain(mark.kept..).collect();
        for (question, about) in undone {
            self.tables[question as usize].forget(&about);
        }
        let unsolved: Vec<u32> = self.trail.borrow_mut().drain(mark.solved..).collect();
        for unknown in unsolved {
            self.solutions.borrow_mut()[unknown as usize] = None;
        }
    }

    pub fn solved(&self) -> usize {
        self.trail.borrow().len()
    }

    /// The answer of a type about some pieces.
    pub fn ask<T: Answer>(&self, about: impl Into<About>) -> Got<T> {
        self.asked.set(self.asked.get() + 1);
        let About(mut about) = about.into();
        let asked = TypeId::of::<T>();
        let Some((_, table)) = self.questions.iter().find(|(of, _)| *of == asked) else {
            return Err(Stop::NoRule(T::NAME, Vec::new()));
        };
        let question = unsafe { &*(self.typed[*table] as *const Question<T>) };
        for piece in &mut about {
            *piece = self.forced(*piece);
        }
        if let Some(kept) = question.kept.borrow().get(&about) {
            return match kept {
                Kept::Is(answer) => Ok(answer.clone()),
                Kept::InWork => Err(Stop::Cycle),
            };
        }
        let kinds = [about[0].kind(), about[1].kind(), about[2].kind()];
        let rule = match question.resolve(kinds) {
            Ok(rule) => &question.rules[rule as usize],
            Err(true) => return Err(Stop::Ambiguous(T::NAME)),
            Err(false) => {
                // no rule takes an unknown here: the question waits
                if let Some(unknown) = about.iter().find(|piece| piece.kind() == UNKNOWN) {
                    return Err(Stop::Waits(unsafe { self.pieces::<Unknown>(UNKNOWN).get(unknown.at()) }.value.0));
                }
                let names = kinds.iter().filter(|kind| **kind != NONE).map(|kind| self.stores()[*kind as usize].name);
                return Err(Stop::NoRule(T::NAME, names.collect()));
            }
        };
        if self.depth.get() == DEEPEST {
            return Err(Stop::TooDeep);
        }
        self.depth.set(self.depth.get() + 1);
        question.kept.borrow_mut().insert(about, Kept::InWork);
        let mark = self.mark();
        let solves = self.solves.get();
        self.ran.set(self.ran.get() + 1);
        let got = (rule.run)(Ask(self), &about);
        self.depth.set(self.depth.get() - 1);
        let holds = matches!(&got, Ok(answer) if answer.holds());
        if T::TRIED && !holds {
            self.back(mark);
        }
        // An answer that holds is kept: what it rests on was solved for
        // good, or is taken back with it. One that does not hold is kept
        // only where nothing was solved on the way to it, even if taken
        // back since: it may not hold under another solution.
        let kept = match &got {
            Ok(_) if holds => true,
            Ok(_) => self.solves.get() == solves,
            Err(_) => false,
        };
        if let (true, Ok(answer)) = (kept, &got) {
            question.kept.borrow_mut().insert(about, Kept::Is(answer.clone()));
            self.log.borrow_mut().push((question.index, about));
        } else {
            question.kept.borrow_mut().remove(&about);
        }
        got
    }

    /// Asks each goal, and again each that waited once something was
    /// solved, until none goes on: the goals that still wait, with what
    /// each waits on, and those that are wrong.
    pub fn settle(&self, goals: Vec<(&'static str, Box<dyn Fn(Ask) -> Got<()> + '_>)>) -> Vec<(&'static str, Stop)> {
        let mut waiting: Vec<_> = goals.into_iter().collect();
        let mut stopped = Vec::new();
        loop {
            let before = self.solved();
            let mut still = Vec::new();
            let mut left = Vec::new();
            for (name, goal) in waiting {
                match goal(Ask(self)) {
                    Ok(()) => {}
                    Err(Stop::Waits(unknown)) => {
                        left.push((name, Stop::Waits(unknown)));
                        still.push((name, goal));
                    }
                    Err(stop) => stopped.push((name, stop)),
                }
            }
            if still.is_empty() || self.solved() == before {
                stopped.extend(left);
                return stopped;
            }
            waiting = still;
        }
    }
}

impl<'e> Ask<'e> {
    pub fn the<T: Answer>(self, about: impl Into<About>) -> Got<T> {
        self.0.ask(about)
    }
    /// A piece of some content: the same piece for the same content.
    pub fn make<K: Kind + Hash + Eq + Clone>(self, piece: K) -> Piece {
        self.0.intern(piece)
    }
    pub fn get<K: Kind>(self, piece: Piece) -> Option<&'e K> {
        self.0.get(piece)
    }
    pub fn solve(self, unknown: &Unknown, to: Piece) {
        self.0.solve(unknown, to);
    }
}

// ---------------------------------------------------------------- rules
pub struct Build<'b> {
    engine: &'b mut Engine,
    pending: Vec<Box<dyn FnOnce(&mut Engine)>>,
}

impl Build<'_> {
    fn add<T: Answer>(&mut self, name: &'static str, pattern: [u16; 3], run: Box<dyn Fn(Ask, &[Piece; 3]) -> Got<T>>) {
        let key = TypeId::of::<T>();
        if !self.engine.questions.iter().any(|(of, _)| *of == key) {
            let index = self.engine.tables.len();
            self.engine.questions.push((key, index));
            self.engine.tables.push(Box::new(Question::<T> {
                index: index as u16,
                rules: Vec::new(),
                resolved: RefCell::default(),
                kept: RefCell::default(),
            }));
            let typed = self.engine.tables[index].typed();
            self.engine.typed.push(typed);
        }
        let table = self.engine.questions.iter().find(|(of, _)| *of == key).expect("the question").1;
        let question = unsafe { &mut *(self.engine.tables[table].typed() as *mut Question<T>) };
        question.rules.push(Rule { name, pattern, run });
    }
}

/// What a parameter of a rule may be: a piece of a kind, or any piece.
pub trait Seen: 'static {
    fn kind(engine: &Engine) -> u16;
    unsafe fn seen<'a>(engine: &'a Engine, piece: &'a Piece) -> &'a Self;
}
impl<K: Kind> Seen for K {
    fn kind(engine: &Engine) -> u16 {
        engine.kind::<K>()
    }
    unsafe fn seen<'a>(engine: &'a Engine, piece: &'a Piece) -> &'a Self {
        unsafe { &engine.pieces::<K>(piece.kind()).get(piece.at()).value }
    }
}
impl<K: Kind> Seen for Entry<K> {
    fn kind(engine: &Engine) -> u16 {
        engine.kind::<K>()
    }
    unsafe fn seen<'a>(engine: &'a Engine, piece: &'a Piece) -> &'a Self {
        unsafe { engine.pieces::<K>(piece.kind()).get(piece.at()) }
    }
}
impl Seen for Known {
    fn kind(_: &Engine) -> u16 {
        KNOWN
    }
    unsafe fn seen<'a>(_: &'a Engine, piece: &'a Piece) -> &'a Self {
        unsafe { &*(piece as *const Piece as *const Known) }
    }
}
impl Seen for Piece {
    fn kind(_: &Engine) -> u16 {
        WILD
    }
    unsafe fn seen<'a>(_: &'a Engine, piece: &'a Piece) -> &'a Self {
        piece
    }
}

/// What an engine is built from: a function, or several.
pub trait Rules<M> {
    fn install(self, build: &mut Build);
}
pub struct Alone<M>(M);
pub struct Asking<M>(M);
pub struct All<M>(M);
pub struct Whole;

macro_rules! function {
    ($($p:ident $at:tt),*) => {
        impl<F, T: Answer, R: IntoGot<T>, $($p: Seen),*> Rules<Alone<(T, R, $($p,)*)>> for F
        where F: Fn($(&$p),*) -> R + 'static {
            fn install(self, build: &mut Build) {
                #[allow(unused_mut)]
                let mut pattern = [NONE; 3];
                $(pattern[$at] = $p::kind(build.engine);)*
                build.add::<T>(std::any::type_name::<F>(), pattern, Box::new(move |ask, about| {
                    self($(unsafe { $p::seen(ask.0, &about[$at]) }),*).into_got()
                }));
            }
        }
        impl<F, T: Answer, R: IntoGot<T>, $($p: Seen),*> Rules<Asking<(T, R, $($p,)*)>> for F
        where F: for<'e> Fn($(&$p,)* Ask<'e>) -> R + 'static {
            fn install(self, build: &mut Build) {
                #[allow(unused_mut)]
                let mut pattern = [NONE; 3];
                $(pattern[$at] = $p::kind(build.engine);)*
                build.add::<T>(std::any::type_name::<F>(), pattern, Box::new(move |ask, about| {
                    self($(unsafe { $p::seen(ask.0, &about[$at]) },)* ask).into_got()
                }));
            }
        }
    };
}
function!(A 0);
function!(A 0, B 1);
function!(A 0, B 1, C 2);

macro_rules! several {
    ($($r:ident $m:ident),*) => {
        impl<$($r: Rules<$m>, $m),*> Rules<All<($($m,)*)>> for ($($r,)*) {
            #[allow(non_snake_case)]
            fn install(self, build: &mut Build) {
                let ($($r,)*) = self;
                $($r.install(build);)*
            }
        }
    };
}
several!(R1 M1);
several!(R1 M1, R2 M2);
several!(R1 M1, R2 M2, R3 M3);
several!(R1 M1, R2 M2, R3 M3, R4 M4);
several!(R1 M1, R2 M2, R3 M3, R4 M4, R5 M5);
several!(R1 M1, R2 M2, R3 M3, R4 M4, R5 M5, R6 M6);
several!(R1 M1, R2 M2, R3 M3, R4 M4, R5 M5, R6 M6, R7 M7);
several!(R1 M1, R2 M2, R3 M3, R4 M4, R5 M5, R6 M6, R7 M7, R8 M8);
several!(R1 M1, R2 M2, R3 M3, R4 M4, R5 M5, R6 M6, R7 M7, R8 M8, R9 M9);
several!(R1 M1, R2 M2, R3 M3, R4 M4, R5 M5, R6 M6, R7 M7, R8 M8, R9 M9, R10 M10);
several!(R1 M1, R2 M2, R3 M3, R4 M4, R5 M5, R6 M6, R7 M7, R8 M8, R9 M9, R10 M10, R11 M11);
several!(R1 M1, R2 M2, R3 M3, R4 M4, R5 M5, R6 M6, R7 M7, R8 M8, R9 M9, R10 M10, R11 M11, R12 M12);

/// The functions of one construct, as it hands them over.
pub struct Set(Box<dyn FnOnce(&mut Build)>);
pub fn set<M>(rules: impl Rules<M> + 'static) -> Set {
    Set(Box::new(move |build| rules.install(build)))
}
impl Rules<Whole> for Set {
    fn install(self, build: &mut Build) {
        (self.0)(build)
    }
}
