//! A syntax error, as data: what it is and the bytes it stands at.
//!
//! No text of a message lives here. The kind holds what a message needs,
//! and whoever prints one reads it.

use crate::TokenKind;

/// One syntax error of a file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SyntaxError {
    pub kind: SyntaxErrorKind,
    /// The offset of the first byte the error stands at.
    pub start: u32,
    /// The offset one past the last.
    pub end: u32,
}

/// What a syntax error is. The variants with no field are the rows of the
/// table of messages of `language/syntax.md`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SyntaxErrorKind {
    /// "found `t`, expected ...".
    Unexpected {
        found: TokenKind,
        expected: &'static [Expectation],
    },
    /// `(e)`: a list of one entry is not a value.
    Grouped,
    /// `name : e` in an argument list.
    ArgumentByColon,
    /// `[a, ..rest]` as a pattern.
    ListPattern,
    /// `x.f = e;`, alone or nested in a pattern.
    PathAsPattern,
    /// `mutable x.pointer = e;`.
    PointerInWrite,
    /// `as` after the scrutinee.
    AsAfterScrutinee,
    /// `loop {` or `loop (`.
    LoopWithoutName,
    /// `->` in the head of a `loop`.
    LoopWithResult,
    /// `break` alone.
    BreakAlone,
    /// `;` after a constructor.
    SemicolonAfterConstructor,
    /// A constructor with no name beside another.
    UnnamedConstructorBesideAnother,
    /// `public (a, b) = e;`.
    PublicBeforePattern,
    /// A character that starts no token.
    CharacterStartsNoToken,
    /// A string not closed on the line it starts on.
    StringNotClosed,
    /// An unknown escape in a string.
    UnknownEscape,
    /// A statement that is not allowed where it stands.
    NotAllowedHere(Misplaced),
}

/// What a parser state could have taken where it found something else.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Expectation {
    Token(TokenKind),
    Expression,
    Pattern,
    Statement,
    Binder,
    Constructor,
    Attribute,
}

/// What stands where it is not allowed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Misplaced {
    /// In a block: `public`, `external`, attributes or a forward declaration.
    TopLevelOnly,
    /// At the top level: a write, an expression, or a binding by a pattern
    /// that is no tuple.
    BlockOnly,
    /// `public` before an entry of a pattern that is not a top-level one.
    PublicInBlock,
}

impl SyntaxErrorKind {
    /// The number of the code of `language/errors.md`: 1 for LUS0001.
    #[must_use]
    pub fn code(self) -> u16 {
        match self {
            Self::CharacterStartsNoToken => 2,
            Self::StringNotClosed => 3,
            Self::UnknownEscape => 4,
            Self::NotAllowedHere(_) => 5,
            _ => 1,
        }
    }
}
