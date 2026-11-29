//! The source a block is read from: the blocks of a file, the names of a
//! file and of a run, what a block asks of what is outside it, the marks,
//! and the roles with the run's table of them. Nothing here takes the
//! `Elaborator`. A module here calls only modules of its folder and of
//! the folders below it (`compiler/architecture.md`, The checker).

pub(crate) mod blocks;
pub(crate) mod marks;
pub(crate) mod names;
pub(crate) mod outside;
pub(crate) mod role_table;
