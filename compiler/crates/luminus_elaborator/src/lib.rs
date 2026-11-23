//! The source into terms: each block of a file elaborated by running the
//! kernel's rules with unknowns, and frozen for the kernel to admit.

mod actions;
mod addresses;
mod arrays;
mod attributes;
mod blocks;
mod call;
mod cases;
mod casts;
mod cells;
mod conditional;
mod constructors;
mod contents;
mod context;
mod copies;
mod crossing;
mod decide;
mod decided;
mod deciders;
mod definition;
mod disjunction;
mod elaboration;
mod equality;
mod expression;
mod extension;
mod front;
mod functions;
mod judgment;
mod kept;
mod literals;
mod local;
mod logs;
mod loops;
mod marks;
mod measure;
mod meetings;
mod names;
mod operators;
mod paths;
mod pieces;
mod places;
mod printer;
mod records;
mod resolve;
mod roles;
mod root_module;
mod rows;
mod scoped;
mod signatures;
mod some;
mod statements;
mod termination;
mod tokens;
mod tuples;
mod unify;
mod unknowns;
mod usage;
mod valid;
mod views;
mod walk;

pub use blocks::{BlockSource, PathWritten, blocks, exported, reaches, written};
pub use definition::elaborate;
pub use extension::{Listed, rules};
pub use names::{
    At, Below, Constructor, Elaborated, Export, ExternalSymbol, Failure, Found, Gives, Header,
    InstanceAt, Key, Module, NameRead, Names, NotChecked, Place, Program, Reached, ReadOf, Slot,
    Stands,
};
pub use operators::of_an_operation;
pub use printer::dump_core;
pub use roles::{Role, Roles, declared as roles_declared};
pub use root_module::MAIN;
