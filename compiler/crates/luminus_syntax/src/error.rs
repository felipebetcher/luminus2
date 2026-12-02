//! A syntax error, as data: what it is and the bytes it stands at.
//!
//! The parser makes a `SyntaxError`, two words and a kind, and formats
//! nothing. `SyntaxError::diagnostic` makes of it the diagnostic that is
//! reported: the code, the message of `language/syntax.md` (Messages) with
//! what it names, and the fix where the bytes of the error alone decide
//! it. O(the tokens expected), which is a few.

use std::ops::Range;

use luminus_diagnostics::{Code, Diagnostic, Message, Value};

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
        expected: Expectations,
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
    /// The C symbol of an `external` with no byte, or with a zero byte.
    SymbolNotC,
    /// A statement that is not allowed where it stands.
    NotAllowedHere(Misplaced),
}

/// What a parser state could have taken where it found something else:
/// one expectation at least, since a list is its first and the rest, so
/// a syntax error never says "expected" of nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Expectations {
    first: Expectation,
    rest: &'static [Expectation],
}

impl Expectations {
    pub(crate) const fn new(first: Expectation, rest: &'static [Expectation]) -> Self {
        Self { first, rest }
    }

    pub(crate) const fn one(first: Expectation) -> Self {
        Self::new(first, &[])
    }

    /// Each expectation, in the order the message writes them.
    pub fn iter(self) -> impl Iterator<Item = Expectation> {
        std::iter::once(self.first).chain(self.rest.iter().copied())
    }
}

/// One thing a parser state could have taken.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Expectation {
    Token(TokenKind),
    Expression,
    Pattern,
    Statement,
    Binder,
    Constructor,
    Attribute,
    /// The end of a comparison, where a second comparison follows the first.
    ComparisonEnd,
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
    /// The code of the error.
    #[must_use]
    pub fn code(self) -> Code {
        match self {
            Self::CharacterStartsNoToken => Code::CharacterStartsNoToken,
            Self::StringNotClosed => Code::StringNotClosed,
            Self::UnknownEscape => Code::UnknownEscape,
            Self::NotAllowedHere(_) => Code::StatementNotAllowedHere,
            Self::Unexpected { .. }
            | Self::Grouped
            | Self::ArgumentByColon
            | Self::ListPattern
            | Self::PathAsPattern
            | Self::PointerInWrite
            | Self::AsAfterScrutinee
            | Self::LoopWithoutName
            | Self::LoopWithResult
            | Self::BreakAlone
            | Self::SemicolonAfterConstructor
            | Self::UnnamedConstructorBesideAnother
            | Self::PublicBeforePattern
            | Self::SymbolNotC => Code::SyntaxError,
        }
    }

    /// The section of `language/` whose rule the error breaks.
    #[must_use]
    pub fn section(self) -> &'static str {
        match self {
            Self::UnnamedConstructorBesideAnother => "syntax.md#inductive-types",
            Self::SymbolNotC => "syntax.md#definitions",
            Self::Unexpected { .. }
            | Self::Grouped
            | Self::ArgumentByColon
            | Self::ListPattern
            | Self::PathAsPattern
            | Self::PointerInWrite
            | Self::AsAfterScrutinee
            | Self::LoopWithoutName
            | Self::LoopWithResult
            | Self::BreakAlone
            | Self::SemicolonAfterConstructor
            | Self::PublicBeforePattern
            | Self::CharacterStartsNoToken
            | Self::StringNotClosed
            | Self::UnknownEscape
            | Self::NotAllowedHere(_) => "syntax.md#grammar",
        }
    }

    /// What the error says beyond the title of its code.
    fn message(self) -> Message {
        Message::new(match self {
            Self::Unexpected { found, expected } => {
                return Message::new("found {found}, expected {expected}")
                    .with("found", Value::Text(written(found)))
                    .with(
                        "expected",
                        Value::List(
                            expected
                                .iter()
                                .map(|expectation| Value::Text(expectation.written()))
                                .collect(),
                        ),
                    );
            }
            Self::Grouped => "a list of one entry is not a value: write `{ e }`",
            Self::ArgumentByColon => "an argument by name is `name = e`",
            Self::ListPattern => "write `.Prepend(a, rest)`",
            Self::PathAsPattern => "a path is not a pattern: a write is `mutable x.f = e`",
            Self::PointerInWrite => "`.pointer` is no step of a write: a write goes to a place",
            Self::AsAfterScrutinee => "put `as` on the branch",
            Self::LoopWithoutName => "a loop has a name: `loop name { ... }`",
            Self::LoopWithResult => "a loop has no result type: the binding does",
            Self::BreakAlone => "a loop is left by its name: `name.break(value)`",
            Self::SemicolonAfterConstructor => "constructors are separated by `,`",
            Self::UnnamedConstructorBesideAnother => {
                "a constructor with no name is the only one of its type: name each"
            }
            Self::PublicBeforePattern => "`public` goes before each name",
            Self::SymbolNotC => "a C symbol is at least one byte, and no zero byte",
            Self::CharacterStartsNoToken | Self::StringNotClosed | Self::UnknownEscape => "",
            Self::NotAllowedHere(Misplaced::TopLevelOnly) => {
                "`public`, `external`, an attribute and a forward declaration stand at the top \
                 level only"
            }
            Self::NotAllowedHere(Misplaced::BlockOnly) => {
                "bind a module, or take the value apart inside a body: a write, an expression \
                 and a pattern that is no tuple stand in a block only"
            }
            Self::NotAllowedHere(Misplaced::PublicInBlock) => {
                "`public` stands before an entry of a pattern of the top level only"
            }
        })
    }
}

/// A token as a message writes it: between backticks where it is always
/// written the same, and by what it is otherwise.
fn written(kind: TokenKind) -> String {
    match kind.spelling() {
        Some(spelling) => format!("`{spelling}`"),
        None => match kind {
            TokenKind::Name => "a name",
            TokenKind::Number | TokenKind::Float => "a number",
            TokenKind::String | TokenKind::UnclosedString => "a string",
            TokenKind::Unknown => "a character that starts no token",
            TokenKind::LeftParenthesis
            | TokenKind::RightParenthesis
            | TokenKind::LeftBrace
            | TokenKind::RightBrace
            | TokenKind::LeftBracket
            | TokenKind::RightBracket
            | TokenKind::Comma
            | TokenKind::Colon
            | TokenKind::Semicolon
            | TokenKind::Dot
            | TokenKind::Ellipsis
            | TokenKind::Equal
            | TokenKind::EqualEqual
            | TokenKind::NotEqual
            | TokenKind::Arrow
            | TokenKind::FatArrow
            | TokenKind::Star
            | TokenKind::Slash
            | TokenKind::Percent
            | TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Less
            | TokenKind::LessEqual
            | TokenKind::Greater
            | TokenKind::GreaterEqual
            | TokenKind::Bar
            | TokenKind::Hash
            | TokenKind::Underscore
            | TokenKind::Sort
            | TokenKind::Type
            | TokenKind::Function
            | TokenKind::Match
            | TokenKind::As
            | TokenKind::Else
            | TokenKind::Loop
            | TokenKind::Break
            | TokenKind::Unbounded
            | TokenKind::Public
            | TokenKind::External
            | TokenKind::SelfValue
            | TokenKind::SelfType
            | TokenKind::Constant
            | TokenKind::Free
            | TokenKind::Linear
            | TokenKind::Ghost
            | TokenKind::Tracked
            | TokenKind::Proposition
            | TokenKind::Pointer
            | TokenKind::Mutable
            | TokenKind::Dereference
            | TokenKind::End => "the end of the file",
        }
        .to_owned(),
    }
}

impl Expectation {
    fn written(self) -> String {
        match self {
            Self::Token(kind) => return written(kind),
            Self::Expression => "an expression",
            Self::Pattern => "a pattern",
            Self::Statement => "a statement",
            Self::Binder => "a binder",
            Self::Constructor => "a constructor",
            Self::Attribute => "an attribute",
            Self::ComparisonEnd => "the end of the comparison, since comparisons do not chain",
        }
        .to_owned()
    }
}

impl SyntaxError {
    /// The error as it is reported, its places the bytes of its file.
    #[must_use]
    pub fn diagnostic(self) -> Diagnostic<Range<u32>> {
        let Self { kind, start, end } = self;
        let diagnostic =
            Diagnostic::new(kind.code(), start..end, kind.message()).found_by(kind.section());
        match kind {
            // The error stands at `(e)`, from its `(` to its `)`.
            SyntaxErrorKind::Grouped => diagnostic
                .with_edit(start..start + 1, "{ ")
                .with_edit(end - 1..end, " }"),
            // The error stands at `name :`, and ends with the `:`.
            SyntaxErrorKind::ArgumentByColon => diagnostic.with_edit(end - 1..end, " ="),
            // The error stands at the `;`.
            SyntaxErrorKind::SemicolonAfterConstructor => diagnostic.with_edit(start..end, ","),
            SyntaxErrorKind::Unexpected { .. }
            | SyntaxErrorKind::ListPattern
            | SyntaxErrorKind::PathAsPattern
            | SyntaxErrorKind::PointerInWrite
            | SyntaxErrorKind::AsAfterScrutinee
            | SyntaxErrorKind::LoopWithoutName
            | SyntaxErrorKind::LoopWithResult
            | SyntaxErrorKind::BreakAlone
            | SyntaxErrorKind::UnnamedConstructorBesideAnother
            | SyntaxErrorKind::PublicBeforePattern
            | SyntaxErrorKind::CharacterStartsNoToken
            | SyntaxErrorKind::StringNotClosed
            | SyntaxErrorKind::UnknownEscape
            | SyntaxErrorKind::SymbolNotC
            | SyntaxErrorKind::NotAllowedHere(_) => diagnostic,
        }
    }
}
