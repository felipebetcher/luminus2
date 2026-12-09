//! Core terms, their constructors and the frozen block.
//!
//! tidy(costless): the modules of the crate
//! tidy(scope decides head_word_encoded): the store of terms, which encodes the head word
//! tidy(scope decides head_count_decoded): the store of terms, which encodes the head word
//! tidy(scope decides head_kind_decoded): the store of terms, which encodes the head word

pub mod arithmetic;
mod block;
mod builder;
mod bytes;
mod declaration;
mod form;
mod handles;
mod inferable;
mod known;
mod levels;
mod read;
mod scope;
mod share;
mod statements;
mod store;

pub use block::{Apart, Block, FreezeError, Reached, Shape};
pub use builder::{
    ArmsBound, Bound, CaseBound, Detached, JoinEnds, RestBound, TakeBound, TermBuilder, Variable,
};
pub use bytes::Unreadable;
pub use declaration::{
    Acts, Binder, Class, Declaration, Default, Ending, Failed, Giving, Holds, Kind, Kinded, Log,
    Measure, Polarities, Polarity, Stated, Termination, Written,
};
pub use form::{BranchForm, EachTerm, Form, Inferables, Terms};
pub use handles::{Branch, ConstructorNumber, Import, Member, Never, Site, Target, Term, Unknown};
pub use inferable::{Checkable, Inferable};
pub use known::{
    AskedBy, AtDeclared, FractionLaw, Instruction, Judgment, Known, LawKind, ListFunction, Memory,
    NumberOf, Operation, Primitive, RepWord, Stating, Table, TagWidth, WrittenPrimitive,
};
pub use levels::{Atom, Edge, Levels, Link, One, OneKind, Place, Variance};
pub use luminus_structures::Name;
pub use read::{Imports, OfSite, Read};
pub use scope::{Among, BinderLevel, Depth, Index, Inside, Named, Opened};
pub use statements::{
    Arm, Arms, Binders, BranchNames, Branches, Case, CaseAt, Ends, Rest, SequenceStatement,
    StatementCursor, Statements, Take, Taker,
};
pub use store::Tag;
