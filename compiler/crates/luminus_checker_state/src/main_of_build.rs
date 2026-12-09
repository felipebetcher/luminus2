//! Which function is `main` of a build (`language/library.md`, `main`):
//! one question, asked of the name a statement defines or a mention
//! writes, by the root module of the build alone. Every gate of the
//! checker that treats `main` apart, its type, a mention of it, the
//! binders its body is entered under and what it leaves, reads it here
//! (`luminus_checker`, `root_module.rs`), so it is decided once. A
//! type the statement declares, `main: T;` or `main: T = ...`, states
//! the type of `main` (`main_declared_type`).
//!
//! Time: O(1), a comparison of the name.

use luminus_abstract_syntax::{Declaring, Name, Node};

use crate::checker::Checker;
use crate::members::Members;
use luminus_names::marks::{Marking, marking};

/// The name of the function a build runs.
pub const MAIN: &str = "main";

/// The `main` of the root module of a build that the statement in work
/// defines: its name, and the value it is defined as, past a mark of
/// kind, none for an `external`. Only `Checker::main_of_build` makes
/// one, so no gate reads the statement as `main` without asking.
#[derive(Clone, Copy)]
pub struct MainOfBuild {
    name: Name,
    value: Option<Node>,
}

impl MainOfBuild {
    /// The name the statement defines.
    #[must_use]
    pub fn name(self) -> Name {
        self.name
    }

    /// The value `main` is defined as, past a mark of kind; none for an
    /// `external`.
    #[must_use]
    pub fn value(self) -> Option<Node> {
        self.value
    }
}

impl Members<'_> {
    /// Whether a name written in the file is `main` of a build: the file
    /// is the root module of a build and the name is `main`. O(1).
    #[must_use]
    pub fn is_main_of_build(&self, written: &str) -> bool {
        self.names().header().root_module && written == MAIN
    }
}

/// The question asks of the statement in work and of the file.
impl<C> Checker<'_, C> {
    /// The `main` of a build the statement in work defines, where it
    /// defines one. O(1).
    #[must_use]
    pub fn main_of_build(&self) -> Option<MainOfBuild> {
        let statement = self.here.statement();
        let (name, value) = match statement.statement(statement.root()).declaring() {
            Some(Declaring::Definition { name, value, .. }) => {
                let value = match marking(statement, value) {
                    Marking::Kind(_, operand) => operand,
                    Marking::Plain
                    | Marking::Sort(..)
                    | Marking::Type(..)
                    | Marking::Constant(_)
                    | Marking::Holding { .. } => value,
                };
                (name, Some(value))
            }
            Some(Declaring::External { name, .. }) => (name, None),
            Some(Declaring::Declaration { .. }) | None => return None,
        };
        self.members
            .is_main_of_build(statement.text(name))
            .then_some(MainOfBuild { name, value })
    }

    /// The type the statement in work declares for `main` of a build,
    /// where it declares one: ahead, `main: T;`, or before its value,
    /// `main: T = ...`. It is the type of `main`, which is given the
    /// binders its body is entered under. O(1).
    #[must_use]
    pub fn main_declared_type(&self) -> Option<Node> {
        let statement = self.here.statement();
        let (name, declared_type) = match statement.statement(statement.root()).declaring() {
            Some(Declaring::Declaration {
                name,
                declared_type,
            }) => (name, declared_type),
            Some(Declaring::Definition {
                name,
                declared_type: Some(declared_type),
                ..
            }) => (name, declared_type),
            Some(Declaring::Definition { .. } | Declaring::External { .. }) | None => return None,
        };
        self.members
            .is_main_of_build(statement.text(name))
            .then_some(declared_type)
    }
}
