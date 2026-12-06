//! Comparison: conversion, whether two values are one up to
//! computation, run as one machine over a stack of its own; the pairs it
//! leaves blocked and where two values differ; the unification of
//! indices; when two values of a `type` are one; and the levels of the
//! mentions two values compare.
//!
//! Cost: none here; each module states the cost of its part.

pub mod arguments;
pub mod level;
pub mod literals;
pub mod machine;
pub mod matches;
pub mod one_value;
pub mod opened;
pub mod questions;
pub mod readings;
pub mod spines;
pub mod undecided;
pub mod unify;
pub mod values_of;
pub mod waiting;
pub mod written;
