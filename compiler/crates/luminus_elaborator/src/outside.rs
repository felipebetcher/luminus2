//! What the elaboration of a block asks of what is outside it, beside
//! the parts of members the rules read (`Check::take_reads`) and the
//! names it looks up in other modules (`Elaboration::field`): a name of
//! the file brought by a block before, a path from a root, whether a
//! name is a root, the member that plays a role, the member of the
//! library a rule asked by its row (`luminus_kernel`, `stated.rs`, told
//! where the statement ends, `Check::take_rows_asked`), the instance at
//! a slot the elaborator asks the table, the constructors of a `type` of
//! another block as its module holds them, the C symbol of a declared
//! function of another block, and whether a shape the block writes is
//! held where the file sees it, by an earlier block or a module below.
//!
//! Each question is kept once, in the order first asked (`Asked`), and
//! each has one function that answers it from the names of the file and
//! the modules of the run: the elaboration asks through it, and so does
//! whoever checks that a record of the block still holds
//! (`luminus_records`). So a table the run keeps is read by its slot,
//! and an entry added elsewhere in it changes no answer kept.
//!
//! Each answer is O(1) expected, or O(log32) of the blocks of the run
//! for a module found by a block; the role a member plays is O(the
//! modules of roles).

use std::cell::RefCell;
use std::sync::Arc;

use luminus_kernel::StatedRow;
use luminus_structures::Set;
use luminus_terms::{Block, Member, Stating};

use crate::names::{Constructor, Names, Program, Reached, Slot, Stands};
use crate::roles::Role;

/// A member as the table of instances keys it: of another block, or of
/// the block in work where the block is none.
pub type Keyed = (Option<Arc<Block>>, Member);

/// A question the elaboration of a block asked of what is outside it.
#[derive(Clone)]
pub enum Asked {
    /// What a name of the file stands for, brought by a statement before
    /// this one.
    Name { name: String, before: u32 },
    /// What a path from a root reaches: the root first, a dot between
    /// the steps.
    Path(String),
    /// Whether a name is a root of the run.
    Root(String),
    /// The member that plays a role.
    Role(Role),
    /// The member of the library a rule asked by a row.
    Row(Row),
    /// The instance at the slot of a trait and a former.
    Instance(Keyed, Keyed),
    /// The constructors of a `type` of another block, as its module
    /// holds them.
    Constructors(Arc<Block>, Member),
    /// The C symbol of a declared function of another block.
    Symbol(Arc<Block>, Member),
    /// Whether the block of a shape the block writes is held by an
    /// earlier block of the file or a module below it (`shape`).
    Shape(Arc<Block>),
}

/// A row a rule asks a member of the library by (`luminus_kernel`,
/// `StatedRow`), the member it names held by its block.
#[derive(Clone)]
pub enum Row {
    Stating(Stating, Option<(Arc<Block>, Member)>),
    Content,
    List,
}

impl Row {
    /// The row as the kernel asks it.
    #[must_use]
    pub fn stated(&self) -> StatedRow {
        match self {
            Self::Stating(stating, named) => StatedRow::stating(
                *stating,
                named.as_ref().map(|(block, member)| (block, *member)),
            ),
            Self::Content => StatedRow::Content,
            Self::List => StatedRow::List,
        }
    }
}

/// The questions asked so far, each once.
#[derive(Default)]
pub(crate) struct Asking {
    asked: Vec<Asked>,
    seen: Set<(u8, usize, u32, usize, u32, String)>,
}

/// The address of a key, zero for the block in work.
fn address(key: &Keyed) -> usize {
    key.0
        .as_ref()
        .map_or(0, |block| Arc::as_ptr(block) as usize)
}

impl Asking {
    pub(crate) fn ask(cell: &RefCell<Self>, asked: Asked) {
        let at = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
        let member = |member: Member| member.index() as u32;
        let key = match &asked {
            Asked::Name { name, before } => (0, 0, *before, 0, 0, name.clone()),
            Asked::Path(path) => (1, 0, 0, 0, 0, path.clone()),
            Asked::Root(name) => (2, 0, 0, 0, 0, name.clone()),
            Asked::Role(role) => (3, 0, 0, 0, 0, role.name().to_owned()),
            Asked::Row(row) => match row {
                Row::Stating(stating, named) => (
                    4,
                    named.as_ref().map_or(0, |(block, _)| at(block)),
                    named.as_ref().map_or(0, |(_, of)| member(*of)),
                    0,
                    0,
                    format!("{stating:?}"),
                ),
                Row::Content => (4, 0, 0, 1, 0, String::new()),
                Row::List => (4, 0, 0, 2, 0, String::new()),
            },
            Asked::Instance(trait_, former) => (
                5,
                address(trait_),
                member(trait_.1),
                address(former),
                member(former.1),
                String::new(),
            ),
            Asked::Constructors(block, of) => (6, at(block), member(*of), 0, 0, String::new()),
            Asked::Symbol(block, of) => (7, at(block), member(*of), 0, 0, String::new()),
            Asked::Shape(block) => (8, at(block), 0, 0, 0, String::new()),
        };
        let mut asking = cell.borrow_mut();
        if asking.seen.insert(key) {
            asking.asked.push(asked);
        }
    }

    pub(crate) fn take(cell: &RefCell<Self>) -> Vec<Asked> {
        std::mem::take(&mut cell.borrow_mut().asked)
    }
}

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
        _ => None,
    }
}

/// The member of the library a row asks for, in the rows a block of the
/// file added next is given (`Names::rows_in_force`).
#[must_use]
pub fn row<'a>(
    names: &'a Names,
    program: &'a Program,
    row: &Row,
) -> Option<(&'a Arc<Block>, Member)> {
    names.rows_in_force(program).member(row.stated())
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
/// of the former hold it (`operators.rs`, The table of instances): the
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
/// kernel keeps one block of a shape for the whole run
/// (`Kernel::admit_shape`), whichever module wrote it first, so a module
/// that also writes it and that the file does not reach may be checked
/// by then or not: it is no fact of the file, and none is read. O(log32
/// of the shapes below).
#[must_use]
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
