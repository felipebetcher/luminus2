//! The reduced form of the source: what the checker reads in place of the
//! syntax tree.
//!
//! tidy(costless): the modules of the crate

mod file;
mod form;
mod nodes;
mod origin;
mod statement;
#[cfg(test)]
mod tests;

pub use file::ReducedFile;
pub use form::{
    Attribute, BinderForm, Binding, Branch, ConstructorDeclaration, Declaring, Entry, Expression,
    FunctionWritten, Head, InductiveType, LiteralKind, Mark, Marked, Naming, OfPlace, Operands,
    OperationForm, PartWithEnds, Pattern, Postfix, StatementForm, Step, TypeSource,
};
pub use nodes::{Literal, Name, Node, NodeKind, NodeOfStatement, Operator, Text, unwritten};
pub use origin::Origin;
pub use statement::{Children, Statement};
