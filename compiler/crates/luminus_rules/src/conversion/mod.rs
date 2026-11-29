//! Weak head, conversion and what it leaves blocked, the rules of computation
//! in force, the steps a comparison opens (equations, casts, rows of `Equal`,
//! layout, rep, floats), the reading of numbers, and what conversion asks of
//! a type (the walk, the class, what can be built, the judgments, levels).
//! It is one knot: each of these calls weak head or conversion back.

pub(crate) mod addresses;
pub(crate) mod arithmetic;
pub(crate) mod built;
pub(crate) mod calls;
pub(crate) mod cast;
pub(crate) mod checked;
pub(crate) mod class;
pub(crate) mod computation;
pub(crate) mod constructors;
pub(crate) mod convert;
pub(crate) mod equality;
pub(crate) mod equation;
pub(crate) mod floats;
pub(crate) mod goals;
pub(crate) mod judgment;
pub(crate) mod kinds;
pub(crate) mod known;
pub(crate) mod layer;
pub(crate) mod layout;
pub(crate) mod layout_node;
pub(crate) mod level;
pub(crate) mod memos;
pub(crate) mod mentions;
pub(crate) mod numbers;
pub(crate) mod proposition;
pub(crate) mod reading;
pub(crate) mod rep;
pub(crate) mod sites;
pub(crate) mod spine;
pub(crate) mod telescope;
pub(crate) mod undecided;
pub(crate) mod unify;
pub(crate) mod walk;
pub(crate) mod weak_head;
