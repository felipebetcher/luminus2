//! The lexer: the bytes of a file into its tokens.
//!
//! One pass, O(bytes), that dispatches on the class of the byte a token
//! starts with (a table of 256 entries, as Carbon's `toolchain/lex/lex.cpp`
//! dispatches). A comment is skipped eight bytes at a time
//! (`luminus_structures::find_byte`). A reserved word is told from a name by
//! comparing its bytes, with no hashing. The tokens are two arrays, a kind
//! and a start, 5 bytes a token, as Zig holds them (`lib/std/zig/Ast.zig`,
//! `TokenList`).
//!
//! Two tokens depend on the token before them, so that after lexing white
//! space decides nothing: a `-` right before a digit is the sign of the
//! number unless the token before may end an operand, and a number right
//! after a `.` is never a float.

use luminus_structures::{find_byte, natural};

use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::token::{
    ByteClass, TokenKind, class, float_end, hex_digits, string_end, token_end, word,
};

/// The tokens of one file. The last one is `End`, at the length of the text.
pub(crate) struct Tokens {
    pub(crate) kinds: Vec<TokenKind>,
    pub(crate) starts: Vec<u32>,
}

/// Lexes a text of fewer than 2^32 bytes.
pub(crate) fn lex(text: &str, errors: &mut Vec<SyntaxError>) -> Tokens {
    let bytes = text.as_bytes();
    let mut tokens = Tokens {
        kinds: Vec::with_capacity(bytes.len() / 4),
        starts: Vec::with_capacity(bytes.len() / 4),
    };
    let mut previous = TokenKind::End;
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        let next = bytes.get(at + 1).copied();
        let kind = match class(byte) {
            ByteClass::Space => {
                at += 1;
                continue;
            }
            ByteClass::Letter => {
                let end = token_end(TokenKind::Name, bytes, at);
                word(&bytes[at..end])
            }
            ByteClass::Digit => number(bytes, at, previous),
            ByteClass::Quote => string(bytes, at, errors),
            ByteClass::Punctuation => match (byte, next) {
                (b'/', Some(b'/')) => {
                    at = find_byte(b'\n', &bytes[at..]).map_or(bytes.len(), |length| at + length);
                    continue;
                }
                (b'-', Some(b'0'..=b'9')) if !previous.ends_operand() => {
                    number(bytes, at, previous)
                }
                _ => punctuation(byte, next, bytes.get(at + 2).copied()),
            },
            ByteClass::Other if byte == b'!' && next == Some(b'=') => TokenKind::NotEqual,
            ByteClass::Other => TokenKind::Unknown,
        };
        let end = token_end(kind, bytes, at);
        if kind == TokenKind::Unknown {
            errors.push(error(SyntaxErrorKind::CharacterStartsNoToken, at, end));
        }
        tokens.kinds.push(kind);
        tokens.starts.push(at as u32);
        previous = kind;
        at = end;
    }
    tokens.kinds.push(TokenKind::End);
    tokens.starts.push(bytes.len() as u32);
    tokens
}

fn error(kind: SyntaxErrorKind, start: usize, end: usize) -> SyntaxError {
    SyntaxError {
        kind,
        start: start as u32,
        end: end as u32,
    }
}

/// The kind of the number at `at`, which may start with its sign.
fn number(bytes: &[u8], at: usize, previous: TokenKind) -> TokenKind {
    let plain = token_end(TokenKind::Number, bytes, at);
    let hex = hex_digits(bytes, at + usize::from(bytes[at] == b'-')).is_some();
    if !hex && previous != TokenKind::Dot && float_end(bytes, at) != plain {
        TokenKind::Float
    } else {
        TokenKind::Number
    }
}

/// The number a number token stands for: whether it is below zero, and
/// its magnitude (`luminus_structures::natural`), read from its decimal
/// or its hexadecimal digits. Minus zero is zero. O(d²/81) for d decimal
/// digits, O(d) for hexadecimal ones.
#[must_use]
pub fn number_value(text: &str) -> (bool, Vec<u32>) {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(digits) => (true, digits),
        None => (false, text),
    };
    let magnitude = match hex_digits(digits.as_bytes(), 0) {
        Some(start) => {
            let hex: Vec<u8> = digits.as_bytes()[start..]
                .iter()
                .copied()
                .filter(|&byte| byte != b'_')
                .collect();
            natural::from_hex(&hex)
        }
        None => natural::from_decimal(digits.as_bytes()),
    };
    (negative && !magnitude.is_empty(), magnitude)
}

/// The bytes a string token stands for, its quotes taken off and each
/// escape read (`language/syntax.md`, Tokens): `\n`, `\t`, `\\`, `\"`, `\0`
/// and `\xHH`. An escape the lexer refused stands for nothing. O(the
/// bytes of the token).
#[must_use]
pub fn string_bytes(text: &str) -> Vec<u8> {
    let bytes = text.as_bytes();
    let inner = bytes
        .strip_prefix(b"\"")
        .and_then(|rest| rest.strip_suffix(b"\""))
        .unwrap_or(bytes);
    let mut read = Vec::with_capacity(inner.len());
    let mut at = 0;
    while at < inner.len() {
        if inner[at] != b'\\' {
            read.push(inner[at]);
            at += 1;
            continue;
        }
        match inner.get(at + 1) {
            Some(b'n') => read.push(b'\n'),
            Some(b't') => read.push(b'\t'),
            Some(b'\\') => read.push(b'\\'),
            Some(b'"') => read.push(b'"'),
            Some(b'0') => read.push(0),
            Some(b'x') => {
                let digits = inner
                    .get(at + 2..at + 4)
                    .and_then(|digits| std::str::from_utf8(digits).ok());
                if let Some(byte) = digits.and_then(|digits| u8::from_str_radix(digits, 16).ok()) {
                    read.push(byte);
                    at += 4;
                    continue;
                }
            }
            _ => {}
        }
        at += 2;
    }
    read
}

/// The kind of the string at `at`, with the errors of its escapes.
fn string(bytes: &[u8], at: usize, errors: &mut Vec<SyntaxError>) -> TokenKind {
    let (end, closed) = string_end(bytes, at);
    let content_end = if closed { end - 1 } else { end };
    let mut escape = at + 1;
    while let Some(found) = find_byte(b'\\', &bytes[escape..content_end]) {
        let start = escape + found;
        let length = match bytes.get(start + 1) {
            Some(b'n' | b't' | b'\\' | b'"' | b'0') => 2,
            Some(b'x')
                if bytes.get(start + 2..content_end).is_some_and(|rest| {
                    rest.len() >= 2 && rest[..2].iter().all(u8::is_ascii_hexdigit)
                }) =>
            {
                4
            }
            _ => {
                let mut end = (start + 2).min(content_end);
                while end < content_end && bytes[end] & 0xC0 == 0x80 {
                    end += 1;
                }
                errors.push(error(SyntaxErrorKind::UnknownEscape, start, end));
                end - start
            }
        };
        escape = (start + length).min(content_end);
    }
    if closed {
        TokenKind::String
    } else {
        errors.push(error(SyntaxErrorKind::StringNotClosed, at, end));
        TokenKind::UnclosedString
    }
}

/// The mark of punctuation that starts with `byte`, the longest one.
fn punctuation(byte: u8, next: Option<u8>, third: Option<u8>) -> TokenKind {
    match (byte, next) {
        (b'(', _) => TokenKind::LeftParenthesis,
        (b')', _) => TokenKind::RightParenthesis,
        (b'{', _) => TokenKind::LeftBrace,
        (b'}', _) => TokenKind::RightBrace,
        (b'[', _) => TokenKind::LeftBracket,
        (b']', _) => TokenKind::RightBracket,
        (b',', _) => TokenKind::Comma,
        (b':', _) => TokenKind::Colon,
        (b';', _) => TokenKind::Semicolon,
        (b'.', Some(b'.')) if third == Some(b'.') => TokenKind::Ellipsis,
        (b'.', _) => TokenKind::Dot,
        (b'=', Some(b'=')) => TokenKind::EqualEqual,
        (b'=', Some(b'>')) => TokenKind::FatArrow,
        (b'=', _) => TokenKind::Equal,
        (b'-', Some(b'>')) => TokenKind::Arrow,
        (b'-', _) => TokenKind::Minus,
        (b'*', _) => TokenKind::Star,
        (b'/', _) => TokenKind::Slash,
        (b'%', _) => TokenKind::Percent,
        (b'+', _) => TokenKind::Plus,
        (b'<', Some(b'=')) => TokenKind::LessEqual,
        (b'<', _) => TokenKind::Less,
        (b'>', Some(b'=')) => TokenKind::GreaterEqual,
        (b'>', _) => TokenKind::Greater,
        (b'|', _) => TokenKind::Bar,
        _ => TokenKind::Hash,
    }
}
