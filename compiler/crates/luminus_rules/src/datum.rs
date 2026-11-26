//! Data as the engine holds them.
//!
//! A type the engine holds (a question, an answer, an action, a fact and
//! what it holds, a value a hole is told) is a `Datum`: it says what it is
//! made of (`Datum::Parts`), and this crate alone turns the parts into a
//! word and back (`ValueId`). The parts are numbers, flags, handles, sets
//! and holes, or a tuple of two to four of them: each part has its width
//! in bits (`Word::BITS`), and the parts pack in order from the low bits
//! of one 64-bit word. A datum wider than that is refused where its word
//! is made, when it is compiled. So the engine compares
//! two data by their words, and no code outside this crate reads a word or
//! makes a handle or a hole from a number: a part is a value of its own
//! type, a handle made only by its store and a hole only by the engine.
//! A datum built from its parts (`from_parts`) is the datum its
//! constructor would build.
//!
//! `#[derive(Datum)]` (`luminus_rule`) writes the parts of a fieldless
//! enum and of a structure of at most four fields; a wider datum is
//! interned in the world, and its type holds the handle.
//!
//! A word read back crosses with its kind where the reader names the type
//! (`Erased`): a description, a refusal's data, a value a hole is told.
//! Read as another type, it is none.
//!
//! Time: O(1) for each crossing.

use std::any::TypeId;
use std::fmt;
use std::hash::Hash;

use luminus_structures::{ContentOrder, Contents, Handle, Identity, InternedSet};

/// A datum as the engine holds it: a word with equality and no order,
/// which only this crate reads, and which prints no number.
///
/// ```compile_fail,E0369
/// # use luminus_rules::engine::ValueId;
/// fn compare(first: ValueId, second: ValueId) -> bool { first < second }
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ValueId {
    pub(crate) word: u64,
}

impl fmt::Debug for ValueId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("ValueId")
    }
}

/// What the engine holds: a datum's word is derived from its parts, so
/// equal data give one word.
///
/// Its parts are values of their own types: no handle and no hole is made
/// from a number. It is written for a person by `Debug`, which the trace
/// of a run reads (`luminus_machine`, `trace.rs`).
///
/// ```compile_fail,E0576
/// # use luminus_rules::*;
/// let _ = <u32 as Datum>::of;
/// ```
pub trait Datum: Copy + Identity + fmt::Debug + 'static {
    /// What it is made of: a sealed type whose word only this crate reads.
    type Parts: Word;
    fn parts(self) -> Self::Parts;
    fn from_parts(parts: Self::Parts) -> Self;
}

/// The word of a datum, made and read here alone.
///
/// Where assertions run, the word is read back and must be the datum: a
/// `Datum` written by hand whose parts do not give it back is a fault of
/// the language.
pub(crate) fn word_of<D: Datum>(datum: D) -> ValueId {
    const {
        assert!(
            D::Parts::BITS <= u64::BITS,
            "a datum wider than 64 bits: intern it in the world and hold its handle"
        );
    }
    let id = ValueId {
        word: datum.parts().word(sealed::Token),
    };
    debug_assert!(
        datum_of::<D>(id).identical(&datum),
        "the parts of a `{}` do not give it back",
        std::any::type_name::<D>()
    );
    id
}

/// The datum `id` is the word of.
pub(crate) fn datum_of<D: Datum>(id: ValueId) -> D {
    D::from_parts(D::Parts::of_word(id.word, sealed::Token))
}

mod sealed {
    /// What only this crate builds: a method that takes it is called
    /// here alone.
    #[derive(Clone, Copy)]
    pub struct Token;

    pub trait Sealed {}
}

/// What a datum is made of: a value that packs into the low `BITS` bits
/// of a word. A number, a flag, a handle, a set, a hole, or a tuple of
/// two to four of them, packed in order from the low bits.
///
/// A datum wider than 64 bits is refused when it is compiled:
///
/// ```compile_fail,E0080
/// let _ = luminus_rules::Erased::of((1_u64, true));
/// ```
pub trait Word: sealed::Sealed + Copy + 'static {
    /// The bits it packs into; a tuple's is the sum of its parts'.
    const BITS: u32;
    #[doc(hidden)]
    fn word(self, _: sealed::Token) -> u64;
    #[doc(hidden)]
    fn of_word(word: u64, _: sealed::Token) -> Self;
}

/// The low `bits` bits of a word.
fn mask(bits: u32) -> u64 {
    u64::MAX
        .checked_shr(u64::BITS.saturating_sub(bits))
        .unwrap_or(0)
}

macro_rules! numbers {
    ($($number:ty),*) => {
        $(
            impl sealed::Sealed for $number {}
            impl Word for $number {
                const BITS: u32 = <$number>::BITS;
                fn word(self, _: sealed::Token) -> u64 {
                    u64::from(self)
                }
                fn of_word(word: u64, _: sealed::Token) -> Self {
                    <$number>::try_from(word).expect("the word a number gave")
                }
            }
        )*
    };
}

numbers!(u8, u16, u32, u64);

impl sealed::Sealed for bool {}
impl Word for bool {
    const BITS: u32 = 1;
    fn word(self, _: sealed::Token) -> u64 {
        u64::from(self)
    }
    fn of_word(word: u64, _: sealed::Token) -> bool {
        word != 0
    }
}

impl sealed::Sealed for () {}
impl Word for () {
    const BITS: u32 = 0;
    fn word(self, _: sealed::Token) -> u64 {
        0
    }
    fn of_word(_: u64, _: sealed::Token) {}
}

macro_rules! holes {
    ($($hole:ident),*) => {
        $(
            impl sealed::Sealed for crate::$hole {}
            impl Word for crate::$hole {
                const BITS: u32 = 32;
                fn word(self, _: sealed::Token) -> u64 {
                    u64::from(self.word)
                }
                fn of_word(word: u64, _: sealed::Token) -> Self {
                    crate::$hole {
                        word: u32::try_from(word).expect("the word a hole gave"),
                    }
                }
            }
        )*
    };
}

holes!(Hole, DecidedHole, Name);

/// A handle crosses to the engine as its word, which is never zero; this
/// is the one place a handle's word is read (`clippy.toml`).
#[expect(
    clippy::disallowed_methods,
    reason = "the crossing of a handle to the engine"
)]
mod handles {
    use super::{Handle, InternedSet, Word, sealed};

    impl<T: 'static> sealed::Sealed for Option<Handle<T>> {}
    impl<T: 'static> Word for Option<Handle<T>> {
        const BITS: u32 = 32;
        fn word(self, _: sealed::Token) -> u64 {
            u64::from(self.map_or(0, Handle::word))
        }
        fn of_word(word: u64, _: sealed::Token) -> Self {
            Handle::from_word(u32::try_from(word).expect("the word a handle gave"))
        }
    }
    impl<T: 'static> sealed::Sealed for Handle<T> {}
    impl<T: 'static> Word for Handle<T> {
        const BITS: u32 = 32;
        fn word(self, token: sealed::Token) -> u64 {
            Some(self).word(token)
        }
        fn of_word(word: u64, token: sealed::Token) -> Self {
            Option::of_word(word, token).expect("a handle was given")
        }
    }
    impl<T: 'static> sealed::Sealed for InternedSet<T> {}
    impl<T: 'static> Word for InternedSet<T> {
        const BITS: u32 = 32;
        fn word(self, token: sealed::Token) -> u64 {
            self.root().word(token)
        }
        fn of_word(word: u64, token: sealed::Token) -> Self {
            InternedSet::of_root(Option::of_word(word, token))
        }
    }
}

/// A word being packed or read, part after part from the low bits.
struct Packing {
    word: u64,
    shift: u32,
}

impl Packing {
    fn put<W: Word>(&mut self, part: W, token: sealed::Token) {
        let bits = part.word(token);
        debug_assert_eq!(bits & !mask(W::BITS), 0, "a part wider than its bits");
        self.word |= bits.checked_shl(self.shift).unwrap_or(0);
        self.shift += W::BITS;
    }

    fn take<W: Word>(&mut self, token: sealed::Token) -> W {
        let bits = self.word.checked_shr(self.shift).unwrap_or(0) & mask(W::BITS);
        self.shift += W::BITS;
        W::of_word(bits, token)
    }
}

/// Tuples of words, the first part in the low bits. One wider than a
/// word is refused where its word is made (`word_of`).
macro_rules! tuples {
    ($(($($part:ident $index:tt),+)),*) => {
        $(
            impl<$($part: Word),+> sealed::Sealed for ($($part,)+) {}
            impl<$($part: Word),+> Word for ($($part,)+) {
                const BITS: u32 = 0 $(+ $part::BITS)+;
                fn word(self, token: sealed::Token) -> u64 {
                    let mut packing = Packing { word: 0, shift: 0 };
                    $(packing.put(self.$index, token);)+
                    packing.word
                }
                fn of_word(word: u64, token: sealed::Token) -> Self {
                    let mut packing = Packing { word, shift: 0 };
                    ($(packing.take::<$part>(token),)+)
                }
            }
            impl<$($part: Datum),+> Datum for ($($part,)+)
            where
                ($($part,)+): Identity,
            {
                type Parts = ($($part::Parts,)+);
                fn parts(self) -> Self::Parts {
                    ($(self.$index.parts(),)+)
                }
                fn from_parts(parts: Self::Parts) -> Self {
                    ($($part::from_parts(parts.$index),)+)
                }
            }
        )*
    };
}

tuples!(
    (A 0, B 1),
    (A 0, B 1, C 2),
    (A 0, B 1, C 2, D 3)
);

/// A datum that is its own parts: a number, a flag, a handle, a set, a
/// hole.
macro_rules! own_parts {
    ($($datum:ty),*) => {
        $(
            impl Datum for $datum {
                type Parts = $datum;
                fn parts(self) -> Self {
                    self
                }
                fn from_parts(parts: Self) -> Self {
                    parts
                }
            }
        )*
    };
}

own_parts!(
    u8,
    u16,
    u32,
    u64,
    bool,
    (),
    crate::Hole,
    crate::DecidedHole,
    crate::Name
);

impl<T: 'static> Datum for Handle<T> {
    type Parts = Handle<T>;
    fn parts(self) -> Self {
        self
    }
    fn from_parts(parts: Self) -> Self {
        parts
    }
}

impl<T: 'static> Datum for Option<Handle<T>> {
    type Parts = Option<Handle<T>>;
    fn parts(self) -> Self {
        self
    }
    fn from_parts(parts: Self) -> Self {
        parts
    }
}

impl<T: 'static> Datum for InternedSet<T> {
    type Parts = InternedSet<T>;
    fn parts(self) -> Self {
        self
    }
    fn from_parts(parts: Self) -> Self {
        parts
    }
}

/// A datum with its kind: what crosses back to a reader that names the
/// type, read as that type or as none.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Erased {
    pub(crate) kind: TypeId,
    pub(crate) word: ValueId,
}

impl Erased {
    /// `datum`, with its kind.
    pub fn of<D: Datum>(datum: D) -> Erased {
        Erased {
            kind: TypeId::of::<D>(),
            word: word_of(datum),
        }
    }

    /// The datum, where it is a `D`.
    #[must_use]
    pub fn read<D: Datum>(self) -> Option<D> {
        (self.kind == TypeId::of::<D>()).then(|| datum_of(self.word))
    }

    /// Whether it is a `D`.
    #[must_use]
    pub fn is<D: Datum>(self) -> bool {
        self.kind == TypeId::of::<D>()
    }
}

impl fmt::Debug for Erased {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Erased")
    }
}

/// A hole of the engine: what a maker's description names in its block
/// (`hole`), or a part of a hole's imitation (`head`). The engine makes
/// it; how its maker made it is in it (`decided`, `named`).
///
/// ```compile_fail,E0451
/// let _ = luminus_rules::Hole { word: 1 };
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Hole {
    pub(crate) word: u32,
}

/// A hole its maker decides: bound only by its rule (`decide`), and read
/// only by its decision (`bound`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct DecidedHole {
    pub(crate) word: u32,
}

/// A name: what a maker's description names in its block, which a term
/// holds where a hole goes and no rule tells or reads by its value. It is
/// one for one description and compares by it, as a hole does; what it
/// stands for is the language's to answer, by a question of the name (a
/// kind of the block a function type writes no mark for, `KindAt`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Name {
    pub(crate) word: u32,
}

/// How a maker makes a hole, by its description's type (`Made`): the two
/// low bits of the hole's word.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Making {
    /// A hole any rule may tell.
    Told,
    /// A hole its rule alone decides.
    Decided,
    /// A name, which no rule tells.
    Named,
}

impl Hole {
    /// The hole numbered `number`, made as `making` says: the two low
    /// bits say how.
    pub(crate) fn numbered(number: u32, making: Making) -> Hole {
        let how = match making {
            Making::Told => 0,
            Making::Decided => 1,
            Making::Named => 2,
        };
        let word = number.checked_mul(4).expect("fewer than 2^30 holes") | how;
        Hole { word }
    }

    /// A hole for a test that reads values with holes and runs no rule.
    #[cfg(feature = "raw")]
    #[must_use]
    pub fn raw(number: u32, decides: bool) -> Hole {
        let making = match decides {
            true => Making::Decided,
            false => Making::Told,
        };
        Hole::numbered(number, making)
    }

    /// The hole as one its maker decides, where it is one.
    #[must_use]
    pub fn decided(self) -> Option<DecidedHole> {
        (self.word & 3 == 1).then_some(DecidedHole { word: self.word })
    }

    /// The hole as a name, where its maker made one.
    #[must_use]
    pub fn named(self) -> Option<Name> {
        (self.word & 3 == 2).then_some(Name { word: self.word })
    }
}

impl Name {
    /// The name, as a term holds it.
    #[must_use]
    pub fn hole(self) -> Hole {
        Hole { word: self.word }
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        written_hole(formatter, "Name", '!', self.word)
    }
}

impl ContentOrder for Name {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> std::cmp::Ordering {
        self.hole().content_cmp(&other.hole(), contents)
    }
}

impl DecidedHole {
    /// The hole, as a value holds it.
    #[must_use]
    pub fn hole(self) -> Hole {
        Hole { word: self.word }
    }
}

impl fmt::Debug for Hole {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        written_hole(formatter, "Hole", '?', self.word)
    }
}

impl fmt::Debug for DecidedHole {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        written_hole(formatter, "DecidedHole", '?', self.word)
    }
}

thread_local! {
    /// Whether the engine is writing what it holds for a person to read
    /// (`writing`): a hole is then written with its number.
    static WRITING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `write` run while the engine writes what it holds for a person: a
/// hole, a decided hole and a name are written `?n`, `?n` and `!n` by the
/// engine's number of the hole. Elsewhere they print no number, so no
/// rule reads one. The engine calls it, and only to write a trace.
pub(crate) fn writing<T>(write: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            WRITING.with(|writing| writing.set(self.0));
        }
    }
    let _restore = Restore(WRITING.with(|writing| writing.replace(true)));
    write()
}

/// A hole of the word `word` written: by its number where the engine
/// writes for a person, else by its kind alone.
fn written_hole(
    formatter: &mut fmt::Formatter<'_>,
    kind: &str,
    mark: char,
    word: u32,
) -> fmt::Result {
    if WRITING.with(std::cell::Cell::get) {
        write!(formatter, "{mark}{}", word >> 2)
    } else {
        formatter.write_str(kind)
    }
}

/// Two holes compare by what their makers said of them, which the engine
/// hands the comparison.
impl ContentOrder for Hole {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> std::cmp::Ordering {
        if self == other {
            return std::cmp::Ordering::Equal;
        }
        contents.holes(self.word, other.word)
    }
}

impl ContentOrder for DecidedHole {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> std::cmp::Ordering {
        self.hole().content_cmp(&other.hole(), contents)
    }
}

/// What a maker makes, by its description's type: a `Hole`, a
/// `DecidedHole` its rule alone binds, or a `Name` no rule tells.
pub trait Made: sealed::Sealed + Datum {
    /// How it is made.
    const MAKING: Making;
    #[doc(hidden)]
    fn made(hole: Hole, _: sealed::Token) -> Self;
}

impl Made for Hole {
    const MAKING: Making = Making::Told;
    fn made(hole: Hole, _: sealed::Token) -> Hole {
        hole
    }
}

impl Made for DecidedHole {
    const MAKING: Making = Making::Decided;
    fn made(hole: Hole, _: sealed::Token) -> DecidedHole {
        hole.decided().expect("a hole made to be decided")
    }
}

impl Made for Name {
    const MAKING: Making = Making::Named;
    fn made(hole: Hole, _: sealed::Token) -> Name {
        hole.named().expect("a hole made as a name")
    }
}

/// The hole a maker made, as its description's type says.
pub(crate) fn made<M: Made>(hole: Hole) -> M {
    M::made(hole, sealed::Token)
}

/// What the makers of holes said, read where a place or a part is written
/// (`Placed::place`, `Solution::part`): a description never changes, so
/// the read is a function of the hole. The engine hands it.
#[derive(Clone, Copy)]
pub struct Descriptions<'a> {
    pub(crate) said: &'a dyn Fn(Hole) -> Erased,
}

impl Descriptions<'_> {
    /// What `hole`'s maker said, where it said a `D`.
    #[must_use]
    pub fn of<D: Datum>(self, hole: Hole) -> Option<D> {
        (self.said)(hole).read()
    }
}

impl fmt::Debug for Descriptions<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Descriptions")
    }
}

/// A position in the source, compared as the text is: the statement, the
/// node within it, and a place inside the node.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Place {
    pub statement: u32,
    pub node: u32,
    pub within: u32,
}

impl ContentOrder for Place {
    fn content_cmp(&self, other: &Self, _: &Contents<'_>) -> std::cmp::Ordering {
        self.cmp(other)
    }
}

/// When an action runs: the first stage propagates; a later one is a
/// choice, taken at a barrier, the lower stage first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Stage(pub u32);

impl Stage {
    pub const PROPAGATION: Stage = Stage(0);
    /// The stage after every choice, which no kind takes: a frame of a run
    /// that is no choice's is answered "not known" there (`Until`).
    pub const LAST: Stage = Stage(u32::MAX);
}

/// Why a run did not answer: data its rule gives, or the engine's refusal.
///
/// The engine's refusal is a token only the engine makes: a rule receives
/// it and passes it on, and cannot make one.
///
/// ```compile_fail,E0603
/// let _ = luminus_rules::Refusal::TakenBack(luminus_rules::TakenBack(()));
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Refusal {
    /// A rule's refusal, with data of the rule's (`refusal`).
    Data(Erased),
    /// The engine's: an attempt that failed or was stuck, or a question
    /// asked inside itself with nothing assumed.
    TakenBack(TakenBack),
}

impl Refusal {
    /// The rule's data, where it is a `D`.
    #[must_use]
    pub fn data<D: Datum>(self) -> Option<D> {
        match self {
            Refusal::Data(data) => data.read(),
            Refusal::TakenBack(_) => None,
        }
    }
}

/// The refusal of what is posed where no rule of the listing applies to
/// it: every guard said no, or none names it. It is the listing's, as
/// `Engine.v`'s `rule` is total and `rules/DRules.v`'s `rule_of` refuses
/// where no rule is left; it is no engine's refusal, which an attempt
/// failed or stuck gives.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NoRule;

impl Datum for NoRule {
    type Parts = ();
    fn parts(self) {}
    fn from_parts((): ()) -> NoRule {
        NoRule
    }
}

/// The engine's refusal, which only the engine makes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TakenBack(pub(crate) ());

/// A refusal that carries data of the rule's.
pub fn refusal<D: Datum>(data: D) -> Refusal {
    Refusal::Data(Erased::of(data))
}

/// `Err` of a refusal of the rule's.
pub fn refused<T, D: Datum>(data: D) -> Result<T, Refusal> {
    Err(refusal(data))
}

/// What a run gives: an answer, or a refusal.
pub type Answer = Result<ValueId, Refusal>;

#[cfg(test)]
mod tests {
    use super::{Hole, Making};

    /// A hole's word says how its maker made it, and gives each kind back
    /// only as itself.
    #[test]
    fn a_hole_says_how_it_was_made() {
        let told = Hole::numbered(7, Making::Told);
        let decided = Hole::numbered(7, Making::Decided);
        let named = Hole::numbered(7, Making::Named);
        assert!(told.decided().is_none() && told.named().is_none());
        assert!(decided.decided().is_some() && decided.named().is_none());
        assert!(named.named().is_some() && named.decided().is_none());
        assert_eq!(named.named().map(super::Name::hole), Some(named));
        assert!(told != decided && decided != named);
    }
}
