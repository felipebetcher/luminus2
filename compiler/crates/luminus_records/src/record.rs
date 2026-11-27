//! The record of a block: the block proposed and what the module needs
//! of it, as bytes another run reads, and taken back.
//!
//! A record holds what `Elaborated` holds that a later block or the
//! report reads: the block, the blocks of the shapes it set apart, the
//! names it exports, the constructors of its types, the place of each
//! member, the roles its members play, the instances they are and the
//! externals that cross to C with their C types (`c_types.rs`). Each
//! member of another block it names, in a term or beside one, is a
//! number into one table of the record, a block by its name
//! (`naming.rs`) and the member's number there; the bytes depend on no
//! address and no order of a map. A statement, where a member or a name
//! is written, is its place among the statements of the block, read back
//! through the block where it stands now (`Keyed`).
//!
//! What a record cannot hold is refused where it is made
//! (`Refused`): a block that did not stand, a block that said anything,
//! a lemma that states a rule of computation, whose rule the elaborator
//! derives with the rules in scope (`rule_stands`), and a block that
//! names a member of a block no other run can find again. Taking a record gives back an `Elaborated` whose
//! block the kernel was shown as it is shown any block: nothing of a
//! record is trusted. The shapes the record set apart are admitted as
//! shapes (`Kernel::admit_shape`), so where the run holds one already
//! the block reads that one.
//!
//! Time and space: O(the words of the block, of its shapes and of what
//! it gives) each way, and the kernel's walk of the block taken.

use std::sync::Arc;

use luminus_elaborator::{
    At, Constructor, Elaborated, Export, ExternalSymbol, Gives, Place, Role, Stands, shape_key_of,
};
use luminus_kernel::{Kernel, LeastRanks};
use luminus_structures::Map;
use luminus_syntax::{Node, Token};
use luminus_terms::{Block, Member};

use crate::c_types::{read_prototype, write_prototype};
use crate::key::{Keyed, statement_at};
use crate::naming::{BlockName, Naming, Scope};
use crate::words::{In, Out, Unreadable};

/// The format of a record. It changes whenever what a record holds, or
/// how it is written, changes; the format of a block is written beside
/// it (`luminus_terms::FORMAT`).
pub const FORMAT: u32 = 4;

/// Why a block has no record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    /// The block did not stand, or has no member.
    NotWhole,
    /// Its elaboration said an error or a warning, whose message names
    /// what the source names where it stands.
    Said,
    /// A lemma of it states a rule of computation, which the elaborator
    /// asks of the rules in scope where it is declared.
    StatesRules,
    /// It names a member of a block that no name finds again.
    Unnamed,
    /// It writes a place or a name at a statement of another block.
    Elsewhere,
    /// Its elaboration kept no reads (`luminus_elaborator::Reads`).
    Unread,
}

/// Why a record is not taken.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Miss {
    Unreadable,
    /// A block it names is not in the run.
    Unfound,
    /// The kernel refused the block read back.
    Refused(luminus_kernel::Refused),
}

impl From<Unreadable> for Miss {
    fn from(_: Unreadable) -> Self {
        Self::Unreadable
    }
}

/// The members of other blocks a record names, numbered as first named.
#[derive(Default)]
pub(crate) struct Outside {
    pub(crate) blocks: Vec<BlockName>,
    /// Each block named, by its number.
    pub(crate) held: Vec<Arc<Block>>,
    /// The number of each block named, by its address.
    by_block: Map<usize, u32>,
    pub(crate) members: Vec<(u32, u32)>,
    /// The number of each member named, by its block's number and its own.
    by_member: Map<(u32, u32), u32>,
    /// Whether a block had no name.
    pub(crate) unnamed: bool,
}

impl Outside {
    /// The number of a block, named where it is first met.
    pub(crate) fn block(
        &mut self,
        block: &Arc<Block>,
        naming: &mut Naming,
        scope: Scope<'_>,
    ) -> u32 {
        let address = Arc::as_ptr(block) as usize;
        if let Some(&number) = self.by_block.get(&address) {
            return number;
        }
        let Some(name) = naming.name(block, scope) else {
            self.unnamed = true;
            return 0;
        };
        let number = self.blocks.len() as u32;
        self.blocks.push(name);
        self.held.push(Arc::clone(block));
        self.by_block.insert(address, number);
        number
    }

    /// The number of a member of another block.
    pub(crate) fn member(
        &mut self,
        block: &Arc<Block>,
        member: Member,
        naming: &mut Naming,
        scope: Scope<'_>,
    ) -> u32 {
        let block = self.block(block, naming, scope);
        let key = (block, member.index() as u32);
        if let Some(&number) = self.by_member.get(&key) {
            return number;
        }
        let number = self.members.len() as u32;
        self.members.push(key);
        self.by_member.insert(key, number);
        number
    }
}

/// A member a record names beside its terms: of its own block, or one of
/// the table.
fn write_named(
    out: &mut Out,
    own: &Arc<Block>,
    block: &Arc<Block>,
    member: Member,
    outside: &mut Outside,
    naming: &mut Naming,
    scope: Scope<'_>,
) {
    if Arc::ptr_eq(own, block) {
        out.word(0);
        out.word(member.index() as u32);
    } else {
        out.word(1);
        out.word(outside.member(block, member, naming, scope));
    }
}

/// The record of a block as bytes, with the reads `reads` writes after
/// what the block gives.
///
/// # Errors
///
/// Where the block has no record (`Refused`).
pub(crate) fn write(
    elaborated: &Elaborated,
    keyed: &Keyed,
    naming: &mut Naming,
    scope: Scope<'_>,
    outside: &mut Outside,
) -> Result<Vec<u8>, Refused> {
    let place_of = |statement: u32| keyed.place_of(statement).ok_or(Refused::Elsewhere);
    let Some(block) = elaborated.block.as_ref().filter(|_| elaborated.whole) else {
        return Err(Refused::NotWhole);
    };
    if !elaborated.not_checked.is_empty() || !elaborated.instances_failed.is_empty() {
        return Err(Refused::NotWhole);
    }
    if !elaborated.diagnostics.is_empty() {
        return Err(Refused::Said);
    }
    if !elaborated.rules.is_empty() {
        return Err(Refused::StatesRules);
    }
    // The shapes set apart, each named with its key before the blocks
    // that import them.
    let mut shapes = Vec::new();
    for shape in &elaborated.shapes {
        let (_, former, constructors) = elaborated
            .types
            .iter()
            .find(|(of, _, _)| Arc::ptr_eq(of, shape))
            .ok_or(Refused::Unnamed)?;
        if former.index() != 0 {
            return Err(Refused::Unnamed);
        }
        let key = shape_key_of(constructors);
        naming.shape(shape, &key, scope).ok_or(Refused::Unnamed)?;
        shapes.push((shape, key));
    }
    let mut shape_bytes = Vec::new();
    for (shape, key) in &shapes {
        let number = outside.block(shape, naming, scope);
        let bytes =
            shape.to_bytes(|imported, member| outside.member(imported, member, naming, scope));
        shape_bytes.push((number, bytes, key.clone()));
    }
    let block_bytes =
        block.to_bytes(|imported, member| outside.member(imported, member, naming, scope));
    let mut out = Out::default();
    // Where each part ends, in the order of `PARTS`.
    let mut ends = Vec::with_capacity(PARTS.len());
    out.count(shape_bytes.len());
    for (number, bytes, key) in &shape_bytes {
        out.word(*number);
        out.bytes(bytes);
        out.bytes(key);
    }
    ends.push(out.0.len());
    out.bytes(&block_bytes);
    ends.push(out.0.len());
    out.count(elaborated.exports.len());
    for Export {
        name,
        statement,
        public,
        gives,
    } in &elaborated.exports
    {
        out.text(name);
        out.word(place_of(*statement)?);
        out.flag(*public);
        match gives {
            Gives::Own(None) => out.word(0),
            Gives::Own(Some(member)) => {
                out.word(1);
                out.word(member.index() as u32);
            }
            Gives::Alias(Stands::Member(of, member)) => {
                out.word(2);
                out.word(outside.member(of, *member, naming, scope));
            }
            Gives::Alias(Stands::Module(module)) => {
                out.word(3);
                out.text(module.name());
            }
            Gives::Alias(Stands::Failed(_)) => return Err(Refused::NotWhole),
        }
    }
    ends.push(out.0.len());
    out.count(elaborated.types.len());
    for (of, former, constructors) in &elaborated.types {
        if Arc::ptr_eq(of, block) {
            out.word(0);
        } else {
            let shape = shapes
                .iter()
                .position(|(shape, _)| Arc::ptr_eq(shape, of))
                .ok_or(Refused::Unnamed)?;
            out.word(1 + shape as u32);
        }
        out.word(former.index() as u32);
        out.count(constructors.len());
        for Constructor {
            name,
            member,
            public,
        } in constructors
        {
            match name {
                None => out.word(0),
                Some(name) => {
                    out.word(1);
                    out.text(name);
                }
            }
            out.word(member.index() as u32);
            out.flag(*public);
        }
    }
    ends.push(out.0.len());
    out.count(elaborated.places.len());
    for place in &elaborated.places {
        write_place(&mut out, *place, place_of(place.statement)?);
    }
    ends.push(out.0.len());
    out.count(elaborated.roles.len());
    for (role, member) in &elaborated.roles {
        out.text(role.name());
        out.word(member.index() as u32);
    }
    ends.push(out.0.len());
    out.count(elaborated.instances.len());
    for (slot, member) in &elaborated.instances {
        for (address, of) in [slot.0, slot.1] {
            if address == 0 || address == Arc::as_ptr(block) as usize {
                out.word(0);
                out.word(of.index() as u32);
            } else {
                // A key of the table names a block the run holds: one the
                // block mentions.
                let named = block
                    .imports()
                    .find(|imported| Arc::as_ptr(imported) as usize == address)
                    .cloned();
                let Some(named) = named else {
                    return Err(Refused::Unnamed);
                };
                write_named(&mut out, block, &named, of, outside, naming, scope);
            }
        }
        out.word(member.index() as u32);
    }
    ends.push(out.0.len());
    out.count(elaborated.symbols.len());
    for ExternalSymbol {
        symbol,
        prototype,
        member,
        place,
    } in &elaborated.symbols
    {
        out.bytes(symbol);
        match prototype {
            None => out.word(0),
            Some(prototype) => {
                out.word(1);
                write_prototype(&mut out, prototype);
            }
        }
        match member {
            None => out.word(0),
            Some(member) => out.count(member.index() + 1),
        }
        write_place(&mut out, *place, place_of(place.statement)?);
    }
    ends.push(out.0.len());
    if outside.unnamed {
        return Err(Refused::Unnamed);
    }
    // Each part framed on its own, so that two records are compared a
    // part at a time (`parting`).
    let mut framed = Out::default();
    let mut start = 0;
    for end in ends {
        framed.bytes(&out.0[start..end]);
        start = end;
    }
    Ok(framed.0)
}

/// The parts of what a record gives, in the order written, each framed
/// on its own.
pub(crate) const PARTS: [&str; 8] = [
    "the shapes set apart",
    "the block",
    "the exports",
    "the constructors of its types",
    "the places",
    "the roles",
    "the instances",
    "the externals",
];

/// The parts of what a record gives, each as its bytes.
pub(crate) fn parts<'b>(from: &mut In<'b>) -> Result<Vec<&'b [u8]>, Unreadable> {
    PARTS.iter().map(|_| from.bytes()).collect()
}

/// A place, its statement written as its place in the block.
fn write_place(out: &mut Out, place: Place, statement: u32) {
    out.word(statement);
    match place.at {
        At::Token(token) => {
            out.word(0);
            out.word(token.word());
        }
        At::Node(node) => {
            out.word(1);
            out.word(node.word());
        }
    }
}

fn read_place(from: &mut In<'_>, statements: &[u32]) -> Result<Place, Miss> {
    let statement = statement_at(statements, from.word()?).ok_or(Miss::Unreadable)?;
    let at = match (from.word()?, from.word()?) {
        (0, word) => At::Token(Token::from_word(word).ok_or(Miss::Unreadable)?),
        (1, word) => At::Node(Node::from_word(word).ok_or(Miss::Unreadable)?),
        _ => return Err(Miss::Unreadable),
    };
    Ok(Place { statement, at })
}

/// Reads what `write` wrote, its parts joined again, finds each block it
/// names in the scope, and shows the kernel the block read back.
pub(crate) fn take(
    from: &mut In<'_>,
    statements: &[u32],
    blocks: &[BlockName],
    members: &[(u32, u32)],
    naming: &mut Naming,
    scope: Scope<'_>,
    kernel: &mut Kernel,
) -> Result<Elaborated, Miss> {
    let limits = kernel.limits();
    let count = from.count()?;
    let mut shapes = Vec::with_capacity(count);
    for _ in 0..count {
        let number = from.word()? as usize;
        let bytes = from.bytes()?;
        let key = from.bytes()?;
        shapes.push((number, bytes, key));
    }
    // Each block named, found in the run, or for a shape the record
    // set apart, admitted from its bytes where the run holds none.
    let mut found: Vec<Option<Arc<Block>>> =
        blocks.iter().map(|name| naming.find(name, scope)).collect();
    let resolve = |found: &[Option<Arc<Block>>], number: u32| -> Option<(Arc<Block>, Member)> {
        let &(block, member) = members.get(number as usize)?;
        let block = found.get(block as usize)?.as_ref()?;
        Some((Arc::clone(block), block.member(member)?))
    };
    let mut taken_shapes = Vec::with_capacity(shapes.len());
    for (number, bytes, key) in &shapes {
        let held = found.get(*number).ok_or(Miss::Unreadable)?.clone();
        let shape = match held {
            Some(shape) => shape,
            None => {
                let block = Block::from_bytes(bytes, |import| resolve(&found, import))
                    .map_err(|_| Miss::Unfound)?;
                let shown = kernel.admit_shape(block, key.to_vec(), LeastRanks::new(limits));
                if let Err(refused) = shown.admitted {
                    return Err(Miss::Refused(refused));
                }
                let hash = naming.shape(&shown.block, key, scope);
                if hash.map(BlockName::Shape).as_ref() != blocks.get(*number) {
                    return Err(Miss::Unfound);
                }
                found[*number] = Some(Arc::clone(&shown.block));
                shown.block
            }
        };
        taken_shapes.push(shape);
    }
    if found.iter().any(Option::is_none) {
        return Err(Miss::Unfound);
    }
    let members: Vec<(Arc<Block>, Member)> = (0..members.len() as u32)
        .map(|number| resolve(&found, number))
        .collect::<Option<_>>()
        .ok_or(Miss::Unfound)?;
    let proposed = Block::from_bytes(from.bytes()?, |import| {
        members
            .get(import as usize)
            .map(|(block, member)| (Arc::clone(block), *member))
    })
    .map_err(|_| Miss::Unreadable)?;
    let shown = kernel.admit(proposed, LeastRanks::new(limits));
    if let Err(refused) = shown.admitted {
        return Err(Miss::Refused(refused));
    }
    let block = shown.block;
    let own = |number: u32| block.member(number).ok_or(Miss::Unreadable);
    let named = |from: &mut In<'_>| -> Result<(Arc<Block>, Member), Miss> {
        match from.word()? {
            0 => Ok((Arc::clone(&block), own(from.word()?)?)),
            1 => members
                .get(from.word()? as usize)
                .cloned()
                .ok_or(Miss::Unreadable),
            _ => Err(Miss::Unreadable),
        }
    };
    let count = from.count()?;
    let mut exports = Vec::with_capacity(count);
    for _ in 0..count {
        let name = from.text()?.to_owned();
        let statement = statement_at(statements, from.word()?).ok_or(Miss::Unreadable)?;
        let public = from.flag()?;
        let gives = match from.word()? {
            0 => Gives::Own(None),
            1 => Gives::Own(Some(own(from.word()?)?)),
            2 => {
                let (of, member) = members
                    .get(from.word()? as usize)
                    .cloned()
                    .ok_or(Miss::Unreadable)?;
                Gives::Alias(Stands::Member(of, member))
            }
            3 => {
                let module = from.text()?;
                let module = scope.program.module_named(module).ok_or(Miss::Unfound)?;
                Gives::Alias(Stands::Module(Arc::clone(module)))
            }
            _ => return Err(Miss::Unreadable),
        };
        exports.push(Export {
            name,
            statement,
            public,
            gives,
        });
    }
    let count = from.count()?;
    let mut types = Vec::with_capacity(count);
    for _ in 0..count {
        let of = match from.word()? {
            0 => Arc::clone(&block),
            shape => Arc::clone(
                taken_shapes
                    .get(shape as usize - 1)
                    .ok_or(Miss::Unreadable)?,
            ),
        };
        let former = of.member(from.word()?).ok_or(Miss::Unreadable)?;
        let count = from.count()?;
        let mut constructors = Vec::with_capacity(count);
        for _ in 0..count {
            let name = match from.word()? {
                0 => None,
                1 => Some(from.text()?.to_owned()),
                _ => return Err(Miss::Unreadable),
            };
            let member = of.member(from.word()?).ok_or(Miss::Unreadable)?;
            let public = from.flag()?;
            constructors.push(Constructor {
                name,
                member,
                public,
            });
        }
        types.push((of, former, constructors));
    }
    let count = from.count()?;
    let mut places = Vec::with_capacity(count);
    for _ in 0..count {
        places.push(read_place(from, statements)?);
    }
    let count = from.count()?;
    let mut roles = Vec::with_capacity(count);
    for _ in 0..count {
        let role = Role::of_name(from.text()?).ok_or(Miss::Unreadable)?;
        roles.push((role, own(from.word()?)?));
    }
    let count = from.count()?;
    let mut instances = Vec::with_capacity(count);
    for _ in 0..count {
        let key = |from: &mut In<'_>| -> Result<(usize, Member), Miss> {
            let (of, member) = named(from)?;
            let address = if Arc::ptr_eq(&of, &block) {
                0
            } else {
                Arc::as_ptr(&of) as usize
            };
            Ok((address, member))
        };
        let slot = (key(from)?, key(from)?);
        instances.push((slot, own(from.word()?)?));
    }
    let count = from.count()?;
    let mut symbols = Vec::with_capacity(count);
    for _ in 0..count {
        let symbol = from.bytes()?.to_vec();
        let prototype = match from.word()? {
            0 => None,
            1 => Some(read_prototype(from)?),
            _ => return Err(Miss::Unreadable),
        };
        let member = match from.word()? {
            0 => None,
            number => Some(own(number - 1)?),
        };
        let place = read_place(from, statements)?;
        symbols.push(ExternalSymbol {
            symbol,
            prototype,
            member,
            place,
        });
    }
    Ok(Elaborated {
        block: Some(block),
        whole: true,
        exports,
        types,
        shapes: taken_shapes,
        places,
        diagnostics: Vec::new(),
        not_checked: Vec::new(),
        reads: None,
        names_read: Vec::new(),
        asked: Vec::new(),
        steps: 0,
        rules: Vec::new(),
        roles,
        roles_read: Vec::new(),
        instances,
        instances_failed: Vec::new(),
        symbols,
    })
}
