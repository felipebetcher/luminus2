//! The oracle: `Kernel::admit`, which runs the rules over a finished
//! block with no unknown, and the facts about levels its run keeps. It
//! reaches the rules and nothing of the writer (`crate::writer`).

pub(crate) mod admit;
pub(crate) mod conductor;
pub(crate) mod facts;
pub(crate) mod measure;
pub(crate) mod tries;
