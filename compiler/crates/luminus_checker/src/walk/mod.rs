//! The walk over the source, the top of the checker: each form of an
//! expression and of a statement, a definition and its block, calls,
//! functions, rows, loops and the meetings of paths, the ends of a
//! statement, and the operators. A module here calls only modules of its
//! folder and of the folders below it (`compiler/architecture.md`, The
//! checker).

pub(crate) mod arrays;
pub(crate) mod call;
pub(crate) mod casts;
pub(crate) mod cells;
pub(crate) mod constructors;
pub(crate) mod decide;
pub(crate) mod definition;
pub(crate) mod ends;
pub(crate) mod environment;
pub(crate) mod expected_types;
pub(crate) mod expression;
pub(crate) mod front;
pub(crate) mod functions;
pub(crate) mod labels;
pub(crate) mod layer;
pub(crate) mod literals;
pub(crate) mod local;
pub(crate) mod logs_declared;
pub(crate) mod loop_heads;
pub(crate) mod loops;
pub(crate) mod measure;
pub(crate) mod meetings;
pub(crate) mod operators;
pub(crate) mod paths;
pub(crate) mod places;
pub(crate) mod records;
pub(crate) mod refreezing;
pub(crate) mod root_module;
pub(crate) mod rows;
pub(crate) mod signatures;
pub(crate) mod some;
pub(crate) mod starts;
pub(crate) mod statements;
pub(crate) mod steps;
pub(crate) mod tags;
pub(crate) mod tuples;
pub(crate) mod writes;
