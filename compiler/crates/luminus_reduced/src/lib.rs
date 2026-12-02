//! The reduced form of the source: what the checker reads in place of the
//! syntax tree.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

mod file;
mod form;
mod nodes;
mod origin;
mod statement;

pub use file::ReducedFile;
pub use form::{
    Attribute, BinderForm, Branch, ConstructorDeclaration, Entry, Expression, Head, Level,
    LiteralKind, Mark, Operands, Pattern, Postfix, StatementForm,
};
pub use nodes::{Literal, Name, Node, NodeKind, NodeOfStatement, Operator, Text, unwritten};
pub use origin::Origin;
pub use statement::{Children, Statement};
