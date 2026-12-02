//! The tokens and the tree of the source.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

mod error;
mod form;
mod lexer;
mod parser;
mod token;
mod tree;

pub use error::{Expectation, Expectations, Misplaced, SyntaxError, SyntaxErrorKind};
pub use form::{
    Attribute, BinderForm, Branch, ConstructorDeclaration, Entry, Expression, Level, Mark,
    Operands, Pattern, Postfix, StatementForm,
};
pub use lexer::{number_value, string_bytes};
pub use token::TokenKind;
pub use tree::{Children, Node, NodeKind, Statement, SyntaxTree, Token};

/// A text of 2^32 bytes or more, which no tree holds: an offset is 32 bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TextTooLong;

/// The tree of a text, with its syntax errors. Every text below 2^32 bytes
/// gives a tree. O(bytes) in time and in space.
///
/// # Errors
///
/// When the text has 2^32 bytes or more.
pub fn parse(text: String) -> Result<SyntaxTree, TextTooLong> {
    if u32::try_from(text.len()).is_err() {
        return Err(TextTooLong);
    }
    let mut errors = Vec::new();
    let tokens = lexer::lex(&text, &mut errors);
    let tree = SyntaxTree::new(text, tokens.kinds, tokens.starts);
    Ok(parser::Parser::new(tree, errors).run())
}
