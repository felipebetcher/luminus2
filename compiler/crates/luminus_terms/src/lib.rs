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
mod form;
mod inferable;
mod levels;
mod scope;
mod share;
mod store;

pub use block::{Apart, Block, FreezeError, Reached, Shape};
pub use builder::{
    ArmsBound, Bound, CaseBound, Detached, JoinEnds, RestBound, TakeBound, TermBuilder, Variable,
};
pub use bytes::{FORMAT, Unreadable};
pub use form::{
    Acts, Arm, Arms, AskedBy, AtDeclared, Binder, Binders, Branch, BranchForm, BranchNames,
    Branches, Case, CaseAt, Class, ConstructorNumber, Declaration, Default, EachTerm, Ending, Ends,
    Form, FractionLaw, Giving, Holds, Import, Imports, Inferables, Instruction, Judgment, Kind,
    Kinded, Known, LawKind, Log, Measure, Member, Memory, Never, NumberOf, OfSite, Operation,
    Polarities, Polarity, Primitive, Read, RepWord, Rest, SequenceStatement, Site, Stated,
    StatementCursor, Statements, Stating, Table, TagWidth, Take, Taker, Target, Term, Termination,
    Terms, Unknown, Written, WrittenPrimitive,
};
pub use inferable::{Checkable, Inferable};
pub use levels::{Atom, Edge, Levels, Link, One, OneKind, Place, Variance};
pub use luminus_structures::Name;
pub use scope::{Among, BinderLevel, Depth, Index, Inside, Named, Opened};
pub use store::Tag;
