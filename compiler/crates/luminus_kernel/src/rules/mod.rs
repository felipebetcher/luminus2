//! The rules of the language, which every run runs: the kernel's over a
//! finished block, and an elaborator's over the block it writes. Nothing
//! here names the writer (`crate::writer`).

pub(crate) mod action;
pub(crate) mod arithmetic;
pub(crate) mod asked;
pub(crate) mod built;
pub(crate) mod cast;
pub(crate) mod certificate;
pub(crate) mod check;
pub(crate) mod class;
pub(crate) mod collect;
pub(crate) mod computation;
pub(crate) mod constant;
pub(crate) mod convert;
pub(crate) mod copies;
pub(crate) mod count;
pub(crate) mod decided;
pub(crate) mod equality;
pub(crate) mod equation;
pub(crate) mod evaluate;
pub(crate) mod extension;
pub(crate) mod floats;
pub(crate) mod holds;
pub(crate) mod join;
pub(crate) mod judgment;
pub(crate) mod known;
pub(crate) mod level;
pub(crate) mod matching;
pub(crate) mod memory;
pub(crate) mod mentions;
pub(crate) mod numbers;
pub(crate) mod positive;
pub(crate) mod proposition;
pub(crate) mod reading;
pub(crate) mod reads;
pub(crate) mod replay;
pub(crate) mod rules_in_force;
pub(crate) mod run;
pub(crate) mod shape;
pub(crate) mod spine;
pub(crate) mod termination;
pub(crate) mod typed;
pub(crate) mod typing;
pub(crate) mod unify;
pub(crate) mod value;
pub(crate) mod walk;
