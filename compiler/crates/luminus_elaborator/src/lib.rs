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
mod environment;
mod equality;
mod expression;
mod front;
mod functions;
mod heads;
mod judgment;
mod kept;
mod labels;
mod literals;
mod local;
mod log_entries;
mod logs;
mod loops;
mod marks;
mod measure;
mod meetings;
mod names;
mod operators;
mod outside;
mod parts;
mod paths;
mod pieces;
mod places;
mod printer;
mod records;
mod resolve;
mod roles;
mod root_module;
mod rows;
mod shapes;
mod signatures;
mod some;
mod starts;
mod statements;
mod tags;
mod termination;
mod token_facts;
mod tokens;
mod tuples;
mod unify;
mod unknowns;
mod usage;
mod valid;
mod views;
mod walk;
mod writes;

pub use blocks::{BlockSource, PathWritten, blocks, exported, mentions, reaches, written};
pub use definition::{elaborate, shape_key_of};
pub use names::{
    At, Below, Constructor, Elaborated, Export, ExternalSymbol, Failure, Found, Gives, Header,
    Module, NameRead, Names, NotChecked, Place, Program, Reached, ReadOf, Reads, Stands,
};
pub use outside::{Asked, Instance, Keyed, Row};
pub mod answers {
    //! The one answer to each question a block asks of what is outside
    //! it (`outside.rs`).
    pub use crate::outside::{constructors, instance, name, path, role, root, row, shape, symbol};
}
pub use printer::dump_core;
pub use roles::{Role, Roles, declared as roles_declared};
pub use root_module::MAIN;
pub use starts::is_start;
