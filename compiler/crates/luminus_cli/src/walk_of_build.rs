//! The walk of a build's copies, a step of the run once every file is
//! checked (`luminus_checker`, `build.rs`), and what the backend lowers
//! the build from: the copies written, the copy of `main`, and how each
//! declared function they call runs.
//!
//! Time: the walk's, and the copies and the declared functions once.
//! Space: the copies.

use std::sync::Arc;

use luminus_abstract_syntax::Statement;
use luminus_copies::{Copies, Copy, Implementation};
use luminus_diagnostics::File;
use luminus_names::outside::{implementation, symbol};
use luminus_names::{Module, Program};
use luminus_rules::Admissions;
use luminus_structures::Id;

/// What the backend lowers a build from: its erased copies, the copy of
/// `main`, and how each declared function the copies call runs, by its
/// id (`luminus_names`, `outside.rs`, `implementation`), with the file
/// of `main`.
pub(crate) struct Build {
    pub(crate) copies: Arc<Copies>,
    pub(crate) main: Option<Id<Copy>>,
    pub(crate) implementations: Vec<Option<Implementation>>,
    /// The C symbol of each declared value the copies hold, by its id:
    /// none for a cell of static memory, which the program holds.
    pub(crate) data_symbols: Vec<Option<Vec<u8>>>,
    /// The name of each symbol of the root module the copies hold, in
    /// their order: the name the `public` definition is written by.
    pub(crate) symbol_names: Vec<Option<String>>,
    pub(crate) file: File,
}

/// The walk of a build's copies from the roots of its root module, of
/// these statements, once every file of the run is checked, a root in a
/// block of `failed`, by its address, being none.
pub(crate) fn walked(
    statements: &[Statement<'_>],
    (module, program): (&Module, &Program),
    admissions: &Admissions,
    failed: &[usize],
) -> luminus_checker::Built {
    let mut admissions = admissions.beside();
    luminus_checker::check_build(
        statements,
        (module.names(), program),
        admissions.limits(),
        &mut admissions,
        |block| !failed.contains(&(Arc::as_ptr(block) as usize)),
    )
}

/// What the backend lowers a build from: the copy of `main`, the one
/// whose member the root module names `main`, and how each declared
/// function the copies call runs. O(the copies and the declared
/// functions).
pub(crate) fn built(copies: Arc<Copies>, root: &Module, program: &Program, file: File) -> Build {
    let names = root.names();
    let main = copies.each_copy().find_map(|(id, copy)| {
        let owner = copy.owner()?;
        let (_, name) = names.written(owner.block.as_ref()?, owner.member)?;
        (name == luminus_checker::MAIN).then_some(id)
    });
    let implementations = (0..copies.declared_count())
        .map(|index| {
            let owner = &copies.declared(Id::from_index(index)).owner;
            implementation(names, program, owner.block.as_ref()?, owner.member)
        })
        .collect();
    let data_symbols = (0..copies.data_count())
        .map(|index| {
            let data = copies.data(Id::from_index(index));
            if data.value.is_some() {
                return None;
            }
            let owner = &data.owner;
            symbol(names, program, owner.block.as_ref()?, owner.member).map(<[u8]>::to_vec)
        })
        .collect();
    let symbol_names = copies
        .symbols()
        .iter()
        .map(|symbol| {
            symbol
                .owner
                .block
                .as_ref()
                .and_then(|block| names.written(block, symbol.owner.member))
                .map(|(_, name)| name.to_owned())
        })
        .collect();
    Build {
        copies,
        main,
        implementations,
        data_symbols,
        symbol_names,
        file,
    }
}
