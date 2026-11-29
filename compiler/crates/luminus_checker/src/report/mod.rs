//! What the checker says: a refusal blamed, a term printed as the source
//! writes it, the classes and the count of uses, and what stops a
//! copy. A module here calls only modules of its folder and of the
//! folders below it (`compiler/architecture.md`, The checker).

pub(crate) mod blame;
pub(crate) mod copies;
pub(crate) mod printer;
pub(crate) mod usage;
