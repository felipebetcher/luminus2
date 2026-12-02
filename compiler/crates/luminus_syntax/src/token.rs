//! The kinds of tokens, and where a token ends.
//!
//! A token is kept as its kind and the offset it starts at. Its end is found
//! again by `token_end`, which the lexer itself uses, so the two cannot
//! disagree. For a word or a mark of punctuation that is O(1); for a name, a
//! number or a string it is O(its length).

/// What a token is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum TokenKind {
    LeftParenthesis,
    RightParenthesis,
    LeftBrace,
    RightBrace,
    LeftBracket,
    RightBracket,
    Comma,
    Colon,
    Semicolon,
    Dot,
    Ellipsis,
    Equal,
    EqualEqual,
    NotEqual,
    Arrow,
    FatArrow,
    Star,
    Slash,
    Percent,
    Plus,
    Minus,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Bar,
    Hash,
    /// `_` alone.
    Underscore,
    /// `Type`.
    Sort,
    /// `type`.
    Type,
    Function,
    Match,
    As,
    Else,
    Loop,
    Break,
    Unbounded,
    Public,
    External,
    /// `self`.
    SelfValue,
    /// `Self`.
    SelfType,
    Constant,
    Free,
    Linear,
    Ghost,
    Tracked,
    Proposition,
    Pointer,
    Mutable,
    Dereference,
    Name,
    /// Decimal digits, with a `-` before them where an operand starts.
    Number,
    /// A number with a point or an exponent.
    Float,
    String,
    /// A string its line does not close.
    UnclosedString,
    /// Characters that start no token. The parser steps over it.
    Unknown,
    /// The end of the file.
    End,
}

impl TokenKind {
    /// How the token is written, for one that is always written the same.
    #[must_use]
    pub fn spelling(self) -> Option<&'static str> {
        Some(match self {
            Self::LeftParenthesis => "(",
            Self::RightParenthesis => ")",
            Self::LeftBrace => "{",
            Self::RightBrace => "}",
            Self::LeftBracket => "[",
            Self::RightBracket => "]",
            Self::Comma => ",",
            Self::Colon => ":",
            Self::Semicolon => ";",
            Self::Dot => ".",
            Self::Ellipsis => "...",
            Self::Equal => "=",
            Self::EqualEqual => "==",
            Self::NotEqual => "!=",
            Self::Arrow => "->",
            Self::FatArrow => "=>",
            Self::Star => "*",
            Self::Slash => "/",
            Self::Percent => "%",
            Self::Plus => "+",
            Self::Minus => "-",
            Self::Less => "<",
            Self::LessEqual => "<=",
            Self::Greater => ">",
            Self::GreaterEqual => ">=",
            Self::Bar => "|",
            Self::Hash => "#",
            Self::Underscore => "_",
            Self::Sort => "Type",
            Self::Type => "type",
            Self::Function => "function",
            Self::Match => "match",
            Self::As => "as",
            Self::Else => "else",
            Self::Loop => "loop",
            Self::Break => "break",
            Self::Unbounded => "unbounded",
            Self::Public => "public",
            Self::External => "external",
            Self::SelfValue => "self",
            Self::SelfType => "Self",
            Self::Constant => "constant",
            Self::Free => "free",
            Self::Linear => "linear",
            Self::Ghost => "ghost",
            Self::Tracked => "tracked",
            Self::Proposition => "proposition",
            Self::Pointer => "pointer",
            Self::Mutable => "mutable",
            Self::Dereference => "dereference",
            Self::Name
            | Self::Number
            | Self::Float
            | Self::String
            | Self::UnclosedString
            | Self::Unknown
            | Self::End => return None,
        })
    }

    /// Whether an operand may end in this token, so that a `-` after it is
    /// the difference and not the sign of a number.
    pub(crate) fn ends_operand(self) -> bool {
        matches!(
            self,
            Self::Name
                | Self::Number
                | Self::Float
                | Self::String
                | Self::UnclosedString
                | Self::Underscore
                | Self::Sort
                | Self::SelfValue
                | Self::SelfType
                | Self::Pointer
                | Self::Dereference
                | Self::Break
                | Self::RightParenthesis
                | Self::RightBracket
                | Self::RightBrace
        )
    }
}

/// What a byte may do in a token.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ByteClass {
    Space,
    /// A letter or `_`.
    Letter,
    Digit,
    Quote,
    /// A byte that starts a mark of punctuation.
    Punctuation,
    /// A byte that starts no token.
    Other,
}

/// The class of each byte.
pub(crate) const CLASSES: [ByteClass; 256] = {
    let mut classes = [ByteClass::Other; 256];
    let mut byte = 0;
    while byte < 256 {
        classes[byte] = match byte as u8 {
            b' ' | b'\t' | b'\r' | b'\n' => ByteClass::Space,
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => ByteClass::Letter,
            b'0'..=b'9' => ByteClass::Digit,
            b'"' => ByteClass::Quote,
            b'(' | b')' | b'{' | b'}' | b'[' | b']' | b',' | b':' | b';' | b'.' | b'=' | b'-'
            | b'*' | b'/' | b'%' | b'+' | b'<' | b'>' | b'|' | b'#' => ByteClass::Punctuation,
            _ => ByteClass::Other,
        };
        byte += 1;
    }
    classes
};

pub(crate) fn class(byte: u8) -> ByteClass {
    CLASSES[byte as usize]
}

/// The reserved word a text is, or `Name`.
pub(crate) fn word(text: &[u8]) -> TokenKind {
    match text {
        b"_" => TokenKind::Underscore,
        b"Type" => TokenKind::Sort,
        b"type" => TokenKind::Type,
        b"function" => TokenKind::Function,
        b"match" => TokenKind::Match,
        b"as" => TokenKind::As,
        b"else" => TokenKind::Else,
        b"loop" => TokenKind::Loop,
        b"break" => TokenKind::Break,
        b"unbounded" => TokenKind::Unbounded,
        b"public" => TokenKind::Public,
        b"external" => TokenKind::External,
        b"self" => TokenKind::SelfValue,
        b"Self" => TokenKind::SelfType,
        b"constant" => TokenKind::Constant,
        b"free" => TokenKind::Free,
        b"linear" => TokenKind::Linear,
        b"ghost" => TokenKind::Ghost,
        b"tracked" => TokenKind::Tracked,
        b"proposition" => TokenKind::Proposition,
        b"pointer" => TokenKind::Pointer,
        b"mutable" => TokenKind::Mutable,
        b"dereference" => TokenKind::Dereference,
        _ => TokenKind::Name,
    }
}

/// The offset one past the last byte of the token of `kind` at `start`.
pub(crate) fn token_end(kind: TokenKind, bytes: &[u8], start: usize) -> usize {
    if let Some(spelling) = kind.spelling() {
        return start + spelling.len();
    }
    match kind {
        TokenKind::Name => run(bytes, start, |byte| {
            matches!(class(byte), ByteClass::Letter | ByteClass::Digit)
        }),
        TokenKind::Number => number_end(bytes, start + usize::from(bytes[start] == b'-')),
        TokenKind::Float => float_end(bytes, start),
        TokenKind::String | TokenKind::UnclosedString => string_end(bytes, start).0,
        TokenKind::Unknown => unknown_end(bytes, start),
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
        | TokenKind::End => start,
    }
}

fn run(bytes: &[u8], start: usize, within: impl Fn(u8) -> bool) -> usize {
    bytes[start..]
        .iter()
        .position(|&byte| !within(byte))
        .map_or(bytes.len(), |length| start + length)
}

/// The end of the digits of a number, its sign taken: `0x`, then
/// hexadecimal digits and `_` with at least one digit, or else decimal
/// digits (`language/values.md`, Literals).
fn number_end(bytes: &[u8], start: usize) -> usize {
    if let Some(digits_start) = hex_digits(bytes, start) {
        return run(bytes, digits_start, |byte| {
            byte.is_ascii_hexdigit() || byte == b'_'
        });
    }
    digits(bytes, start)
}

/// Where the digits of a hexadecimal number at `start` begin, after its
/// `0x`, if one stands there.
pub(crate) fn hex_digits(bytes: &[u8], start: usize) -> Option<usize> {
    if !bytes[start..].starts_with(b"0x") {
        return None;
    }
    let after = start + 2;
    let end = run(bytes, after, |byte| {
        byte.is_ascii_hexdigit() || byte == b'_'
    });
    bytes[after..end]
        .iter()
        .any(u8::is_ascii_hexdigit)
        .then_some(after)
}

fn digits(bytes: &[u8], start: usize) -> usize {
    run(bytes, start, |byte| byte.is_ascii_digit())
}

fn digit_at(bytes: &[u8], at: usize) -> bool {
    bytes.get(at).is_some_and(u8::is_ascii_digit)
}

/// The end of the number at `start`, a sign included, read as a float: its
/// digits, a point with a digit after it, and an exponent with its digits.
/// It is the end of the digits where the number has neither.
pub(crate) fn float_end(bytes: &[u8], start: usize) -> usize {
    let mut end = digits(bytes, start + usize::from(bytes[start] == b'-'));
    if bytes.get(end) == Some(&b'.') && digit_at(bytes, end + 1) {
        end = digits(bytes, end + 1);
    }
    if matches!(bytes.get(end), Some(b'e' | b'E')) {
        let signed = matches!(bytes.get(end + 1), Some(b'+' | b'-'));
        let exponent = end + 1 + usize::from(signed);
        if digit_at(bytes, exponent) {
            end = digits(bytes, exponent);
        }
    }
    end
}

/// The end of the string that opens at `start`, and whether it is closed on
/// its line.
pub(crate) fn string_end(bytes: &[u8], start: usize) -> (usize, bool) {
    let mut at = start + 1;
    while let Some(&byte) = bytes.get(at) {
        match byte {
            b'"' => return (at + 1, true),
            b'\n' => break,
            b'\\' if bytes.get(at + 1).is_some_and(|&next| next != b'\n') => at += 2,
            _ => at += 1,
        }
    }
    (at, false)
}

/// The end of the run of bytes at `start` that start no token.
fn unknown_end(bytes: &[u8], start: usize) -> usize {
    let mut at = start;
    while let Some(&byte) = bytes.get(at) {
        let starts_none =
            class(byte) == ByteClass::Other && !(byte == b'!' && bytes.get(at + 1) == Some(&b'='));
        if !starts_none {
            break;
        }
        at += 1;
    }
    at
}
