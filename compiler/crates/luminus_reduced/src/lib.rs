//! The reduced form of the source: what the checker reads in place of the
//! syntax tree.

mod file;
mod form;
mod nodes;
mod origin;
mod statement;

pub use file::ReducedFile;
pub use form::{
    Attribute, BinderForm, Branch, ConstructorDeclaration, Entry, Expression, Head, Level,
    LiteralKind, Mark, Naming, OfPlace, Operands, OperationForm, Pattern, Postfix, StatementForm,
    Step, TypeSource,
};
pub use nodes::{Literal, Name, Node, NodeKind, NodeOfStatement, Operator, Text, unwritten};
pub use origin::Origin;
pub use statement::{Children, Statement};
