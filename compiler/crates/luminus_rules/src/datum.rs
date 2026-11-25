//! Data as the engine holds them.
//!
//! A type the engine holds (a question, an answer, an action, a fact and
//! what it holds, a value a hole is told) is a `Datum`: it says what it is
//! made of (`Datum::Parts`), and this crate alone turns the parts into a
//! word and back (`ValueId`). The parts are numbers, handles, sets and
//! holes, each 32 bits at most, one or two of them. So the engine compares
//! two data by their words, and no code outside this crate reads a word or
//! makes a handle or a hole from a number: a part is a value of its own
//! type, a handle made only by its store and a hole only by the engine.
//! A datum built from its parts (`from_parts`) is the datum its
//! constructor would build.
//!
//! `#[derive(Datum)]` (`luminus_rule`) writes the parts of a fieldless
//! enum and of a structure of one or two fields; a wider datum is interned
//! in the world, and its type holds the handle.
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
/// from a number.
///
/// ```compile_fail,E0576
/// # use luminus_rules::*;
/// let _ = <u32 as Datum>::of;
/// ```
pub trait Datum: Copy + Identity + 'static {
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

/// What a datum is made of: one or two halves, or a word.
pub trait Word: sealed::Sealed + Copy + 'static {
    #[doc(hidden)]
    fn word(self, _: sealed::Token) -> u64;
    #[doc(hidden)]
    fn of_word(word: u64, _: sealed::Token) -> Self;
}

/// A part of 32 bits: a pair of two is a word.
pub trait Half: Word {
    #[doc(hidden)]
    fn half(self, _: sealed::Token) -> u32;
    #[doc(hidden)]
    fn of_half(half: u32, _: sealed::Token) -> Self;
}

macro_rules! halves {
    ($($half:ty => |$value:ident| $to:expr, |$word:ident| $from:expr;)*) => {
        $(
            impl sealed::Sealed for $half {}
            impl Half for $half {
                fn half(self, _: sealed::Token) -> u32 {
                    let $value = self;
                    $to
                }
                fn of_half($word: u32, _: sealed::Token) -> Self {
                    $from
                }
            }
            impl Word for $half {
                fn word(self, token: sealed::Token) -> u64 {
                    u64::from(self.half(token))
                }
                fn of_word(word: u64, token: sealed::Token) -> Self {
                    Self::of_half(u32::try_from(word).expect("the word a half gave"), token)
                }
            }
        )*
    };
}

halves! {
    u32 => |value| value, |word| word;
    bool => |value| u32::from(value), |word| word != 0;
    () => |value| { let () = value; 0 }, |word| { let _ = word; };
    crate::Hole => |value| value.word, |word| crate::Hole { word };
    crate::DecidedHole => |value| value.word, |word| crate::DecidedHole { word };
}

/// A handle crosses to the engine as its word, which is never zero; this
/// is the one place a handle's word is read (`clippy.toml`).
#[expect(
    clippy::disallowed_methods,
    reason = "the crossing of a handle to the engine"
)]
mod handles {
    use super::{Half, Handle, InternedSet, Word, sealed};

    impl<T: 'static> sealed::Sealed for Option<Handle<T>> {}
    impl<T: 'static> Half for Option<Handle<T>> {
        fn half(self, _: sealed::Token) -> u32 {
            self.map_or(0, Handle::word)
        }
        fn of_half(half: u32, _: sealed::Token) -> Self {
            Handle::from_word(half)
        }
    }
    impl<T: 'static> sealed::Sealed for Handle<T> {}
    impl<T: 'static> Half for Handle<T> {
        fn half(self, token: sealed::Token) -> u32 {
            Some(self).half(token)
        }
        fn of_half(half: u32, token: sealed::Token) -> Self {
            Option::of_half(half, token).expect("a handle was given")
        }
    }
    impl<T: 'static> sealed::Sealed for InternedSet<T> {}
    impl<T: 'static> Half for InternedSet<T> {
        fn half(self, token: sealed::Token) -> u32 {
            self.root().half(token)
        }
        fn of_half(half: u32, token: sealed::Token) -> Self {
            InternedSet::of_root(Option::of_half(half, token))
        }
    }
    macro_rules! whole {
        ($($half:ty),*) => {
            $(
                impl<T: 'static> Word for $half {
                    fn word(self, token: sealed::Token) -> u64 {
                        u64::from(self.half(token))
                    }
                    fn of_word(word: u64, token: sealed::Token) -> Self {
                        Self::of_half(u32::try_from(word).expect("the word a half gave"), token)
                    }
                }
            )*
        };
    }
    whole!(Option<Handle<T>>, Handle<T>, InternedSet<T>);
}

impl sealed::Sealed for u64 {}
impl Word for u64 {
    fn word(self, _: sealed::Token) -> u64 {
        self
    }
    fn of_word(word: u64, _: sealed::Token) -> u64 {
        word
    }
}

/// Two halves in one word: the first in the low half.
impl<A: Half, B: Half> sealed::Sealed for (A, B) {}
impl<A: Half, B: Half> Word for (A, B) {
    fn word(self, token: sealed::Token) -> u64 {
        u64::from(self.0.half(token)) | u64::from(self.1.half(token)) << 32
    }
    fn of_word(word: u64, token: sealed::Token) -> (A, B) {
        let (low, high) = (word & 0xffff_ffff, word >> 32);
        (
            A::of_half(u32::try_from(low).expect("a half"), token),
            B::of_half(u32::try_from(high).expect("a half"), token),
        )
    }
}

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

own_parts!(u32, u64, bool, (), crate::Hole, crate::DecidedHole);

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

/// A pair of two data of 32 bits.
impl<A: Datum<Parts: Half>, B: Datum<Parts: Half>> Datum for (A, B)
where
    (A, B): Identity,
{
    type Parts = (A::Parts, B::Parts);
    fn parts(self) -> Self::Parts {
        (self.0.parts(), self.1.parts())
    }
    fn from_parts((first, second): Self::Parts) -> Self {
        (A::from_parts(first), B::from_parts(second))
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
/// it; whether its maker decides it is in it (`decided`).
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

impl Hole {
    /// The hole as one its maker decides, where it is one.
    #[must_use]
    pub fn decided(self) -> Option<DecidedHole> {
        (self.word & 1 == 1).then_some(DecidedHole { word: self.word })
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
        formatter.write_str("Hole")
    }
}

impl fmt::Debug for DecidedHole {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("DecidedHole")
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

/// What a maker makes, by its description's type: a `Hole`, or a
/// `DecidedHole` its rule alone binds.
pub trait Made: sealed::Sealed + Datum {
    /// Whether its rule alone decides it.
    const DECIDES: bool;
    #[doc(hidden)]
    fn made(hole: Hole, _: sealed::Token) -> Self;
}

impl Made for Hole {
    const DECIDES: bool = false;
    fn made(hole: Hole, _: sealed::Token) -> Hole {
        hole
    }
}

impl Made for DecidedHole {
    const DECIDES: bool = true;
    fn made(hole: Hole, _: sealed::Token) -> DecidedHole {
        hole.decided().expect("a hole made to be decided")
    }
}

/// The hole a maker made, as its description's type says.
pub(crate) fn made<M: Made>(hole: Hole) -> M {
    M::made(hole, sealed::Token)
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
