//! The end of a statement and of a block: the rules of a declaration,
//! admission, positivity, copies, crossing to C, the cycles of termination,
//! and the checks of what a block states it knows.

pub(crate) mod admitted;
pub(crate) mod check;
pub(crate) mod copies;
pub(crate) mod crossing;
pub(crate) mod declarations;
pub(crate) mod declaring;
pub(crate) mod ends;
pub(crate) mod known;
pub(crate) mod positive;
pub(crate) mod termination;
