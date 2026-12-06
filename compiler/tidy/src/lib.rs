//! The tidy: what the structure of the compiler's code must keep, read
//! from the text of the sources and the manifests, with no build. It
//! depends on nothing, so it runs before anything is compiled.
//!
//! A convention the type system cannot hold is a rule here, checked by a
//! scan of the sources (`compiler/CLAUDE.md`). Where a place is excused
//! from a rule, a mark beside the code says why (`marks.rs`), so a file
//! moved or renamed carries its marks and rewrites no list. A rule's scope
//! is said by the groups of crates its manifest declares, never by the
//! name of a crate (`workspace.rs`, `Group`), and the wall between groups
//! is one table (`walls.rs`). What stays a list is keyed by a question or
//! a role, which a move does not change: the patterns of `questions.rs`,
//! the variants of `variants.rs` and the roles of `roles.rs`. The marks of
//! each rule and group are counted against the counts of `counts.rs`,
//! which change only by an edit, so a mark added is read twice.
//!
//! Each module checks the rules its top says, with why.
//!
//! Time: O(the bytes of the sources), read once; each check states its
//! own.

pub mod constants;
pub mod constructors;
pub mod costs;
pub mod counts;
pub mod drivers;
pub mod layers;
pub mod marks;
pub mod questions;
pub mod recursions;
pub mod roles;
pub mod rules;
pub mod source;
pub mod tables;
pub mod text;
pub mod variants;
pub mod waits;
pub mod walls;
pub mod workspace;

use marks::{Ledger, Refusal};
use std::collections::BTreeMap;
use std::path::Path;
use workspace::{Group, Workspace};

/// What the tidy refused in the compiler at `compiler`, and the marks it
/// counted, by their key and group.
pub fn check(compiler: &Path) -> (Vec<Refusal>, BTreeMap<(String, Group), u32>) {
    let workspace = Workspace::read(compiler);
    let mut ledger = Ledger::new(&workspace);
    walls::check(&workspace, &mut ledger);
    recursions::check(&workspace, &mut ledger);
    questions::check(&workspace, &mut ledger);
    waits::check(&workspace, &mut ledger);
    constants::check(&workspace, &mut ledger);
    constructors::check(&workspace, &mut ledger);
    source::check(&workspace, &mut ledger);
    roles::check(&workspace, &mut ledger);
    layers::check(&workspace, &mut ledger);
    drivers::check(&workspace, &mut ledger);
    costs::check(&workspace, &mut ledger);
    tables::check(&workspace, &mut ledger);
    variants::check(&workspace, &mut ledger);
    ledger.finish()
}
