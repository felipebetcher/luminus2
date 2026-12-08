//! What the check of a block asks of what is outside it, beside
//! the parts of members the rules read and the names it looks up in
//! other modules (`Members::names`): a name of the file brought by a
//! block before, a path from a root, whether a name is a root, the
//! member that plays a role, the member of the library a rule asked by
//! its row (`luminus_rules`, `stated.rs`), the instance at a slot the
//! checker asks the table, the constructors of a `type` of another
//! block as its module holds them, the C symbol of a declared function
//! of another block, and whether a shape the block writes is held where
//! the file sees it, by an earlier block or a module below; and, for a
//! build, how a declared function runs.
//!
//! Each question has one function that answers it from the names of the
//! file and the modules of the run. So a table the run keeps is read by
//! its slot, and an entry added elsewhere in it changes no answer.
//!
//! Each answer is O(1) expected, or O(log32) of the blocks of the run
//! for a module found by a block; the role a member plays is O(the
//! modules of roles).

use std::sync::Arc;

use luminus_rules::terms::{Block, Member};

use crate::names::{Constructor, Names, Program, Reached, Slot, Stands};
use crate::role_table::Role;
use luminus_copies::Implementation;

/// What a name of the file stands for to a statement: brought by a
/// statement before it.
#[must_use]
pub fn name<'a>(names: &'a Names, name: &str, before: u32) -> Option<&'a Stands> {
    names
        .entries
        .get(name)
        .filter(|named| named.statement < before)
        .map(|named| &named.stands)
}

/// What a path from a root reaches.
#[must_use]
pub fn path(program: &Program, path: &str) -> Option<Reached> {
    program.reached(path)
}

/// Whether a name is a root of the run.
#[must_use]
pub fn root(program: &Program, name: &str) -> bool {
    program.is_root(name)
}

/// The block and the member that play a role, as a file sees it: of an
/// earlier block of the file, or of the module of roles that declares
/// it where that module is below the file.
#[must_use]
// tidy(decides roles_get): the one lookup of a role: the file's own, then the module of roles the
// run's table names, which the checker asks and whoever verifies a record of it
pub fn role<'a>(
    names: &'a Names,
    program: &'a Program,
    role: Role,
) -> Option<(&'a Arc<Block>, Member)> {
    if let Some((block, member)) = names.roles.get(&role) {
        return Some((block, *member));
    }
    let (module, _) = program.roles.declaration(role)?;
    if !names.header.below.reaches_roles_of(module) {
        return None;
    }
    match program.module(program.roles.file(module))? {
        Stands::Module(module) => module
            .names
            .roles
            .get(&role)
            .map(|(block, member)| (block, *member)),
        Stands::Member(..) | Stands::Failed(_) => None,
    }
}

/// What the table of instances holds at a slot outside the block in
/// work.
pub enum Instance<'a> {
    /// The instance, a member of a block admitted.
    Declared(&'a Arc<Block>, Member),
    /// None, where an instance whose type failed may be the one: the name
    /// of the definition, and where it failed.
    RestsOn(&'a str, &'a crate::names::Failure),
    Absent,
}

/// The instance at a slot as the file and the modules of the trait and
/// of the former hold it (`luminus_checker_asking`, `instances.rs`, The table of instances): the
/// file holds a slot whose keys are of the file or of the block in work,
/// and the module of a key of another file holds the rest.
#[must_use]
pub fn instance<'a>(names: &'a Names, program: &'a Program, slot: Slot) -> Instance<'a> {
    if let Some((block, member)) = names.instances.get(&slot) {
        return Instance::Declared(block, *member);
    }
    let own = |address: usize| address == 0 || names.holds(address);
    let mut rests = None;
    if own(slot.0.0) || own(slot.1.0) {
        rests = names
            .instances_failed
            .first()
            .map(|(name, failure)| (name.as_str(), failure));
    }
    for address in [slot.0.0, slot.1.0] {
        if own(address) {
            continue;
        }
        if let Some((found, failed)) = program.instance(address, slot) {
            if let Some((block, member)) = found {
                return Instance::Declared(block, *member);
            }
            rests = rests.or(failed
                .first()
                .map(|(name, failure)| (name.as_str(), failure)));
        }
    }
    match rests {
        Some((name, failure)) => Instance::RestsOn(name, failure),
        None => Instance::Absent,
    }
}

/// The constructors of a `type` of another block, as the module of its
/// block holds them, or a module that writes it where it is a shape.
#[must_use]
pub fn constructors<'a>(
    names: &'a Names,
    program: &'a Program,
    block: &Arc<Block>,
    member: Member,
) -> Option<&'a [Constructor]> {
    let address = Arc::as_ptr(block) as usize;
    let key = (address, member);
    let held = match program.home(address) {
        Some(module) => &module.names,
        // A shape, which no module holds.
        None => shape(names, block).unwrap_or(names),
    };
    held.types.get(&key).map(Vec::as_slice)
}

/// The names that hold the block of a shape, which name its
/// constructors: the file's, where an earlier block of it wrote the
/// shape, or a module's below the file that writes it (`Below`). The
/// rules keep one block of a shape for the whole run
/// (`Admissions::admit_shape`), whichever module wrote it first, so a module
/// that also writes it and that the file does not reach may be checked
/// by then or not: it is no fact of the file, and none is read. O(log32
/// of the shapes below).
#[must_use]
// tidy(decides shape): `Names::shape`, the block of a shape, no value
pub fn shape<'a>(names: &'a Names, block: &Arc<Block>) -> Option<&'a Names> {
    let address = Arc::as_ptr(block) as usize;
    if names.shape(address).is_some() {
        return Some(names);
    }
    let module = names.header.below.shape(address)?;
    Some(&module.names)
}

/// The C symbol of a declared function of another block: of an earlier
/// block of the file, or of the module of its block, where neither is of
/// the library, whose declared functions are instructions of the
/// backend.
#[must_use]
pub fn symbol<'a>(
    names: &'a Names,
    program: &'a Program,
    block: &Arc<Block>,
    member: Member,
) -> Option<&'a [u8]> {
    let address = Arc::as_ptr(block) as usize;
    match names.external_symbols.get(&(address, member)) {
        Some(symbol) if !names.header.library => Some(symbol.as_slice()),
        Some(_) => None,
        None => program
            .home(address)
            .filter(|module| !module.names.header.library)
            .and_then(|module| module.names.external_symbols.get(&(address, member)))
            .map(Vec::as_slice),
    }
}

/// How a declared function of a block runs (`language/compilation.md`,
/// Declared functions): the row of the backend's table of the role it
/// plays, or else its C symbol. None for a declared function of the
/// library that plays no row, which a build that calls it refuses as a
/// fault of the compiler (LUS9003). O(1) expected.
#[must_use]
pub fn implementation(
    names: &Names,
    program: &Program,
    block: &Arc<Block>,
    member: Member,
) -> Option<Implementation> {
    let role = names.role_of(block, member).or_else(|| {
        program
            .home(Arc::as_ptr(block) as usize)
            .and_then(|module| module.names.role_of(block, member))
    });
    if let Some(row) = role.and_then(Role::row) {
        return Some(Implementation::Row(row));
    }
    symbol(names, program, block, member).map(|symbol| Implementation::Symbol(symbol.to_vec()))
}
