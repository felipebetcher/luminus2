//! The record of a block: what elaborating it gave (`Elaborated`),
//! written as bytes and read back, so that a run takes it in place of the
//! elaboration (`luminus_cli`, `Base`). Whoever takes a record gives it
//! the names and the modules of the blocks before it, as an elaboration
//! is given them, and does with it what it does with an elaboration: so
//! what follows from a record is what follows from the elaboration it
//! was written from.
//!
//! A record names a block by a number its writer gives, every block it
//! names written once before the records that name it, and a module by
//! its name. A member a slot of the table of instances keys by the
//! address of its block is written by that block's number, and read back
//! at the address of the block of that number, so the keys hold for the
//! blocks read. The rules of computation the lemmas of the block state
//! are written as the members that state them and asked again when the
//! record is read, of the same names and modules, as the elaboration
//! asked (`Names::rules_stated`): a rule is derived from its block, and
//! what is derived is not kept. A record whose rules are not those asked
//! again is damaged.
//!
//! A part of an elaboration a record cannot hold is refused when it is
//! written (`Unrecorded`), and no record is written: what the rules
//! read of other blocks (`Elaborated::reads`), and the externals that
//! cross to C (`Elaborated::symbols`). The core gives neither.
//!
//! Time: O(the bytes of the record) to write and to read, and to read
//! the rules asked again.

use std::sync::Arc;

use luminus_kernel::Limits;
use luminus_structures::{ByteReader, ByteWriter, Damaged, OnDisk};
use luminus_terms::{Block, Member};

use crate::{Elaborated, Export, Gives, Key, Module, NameRead, Names, Program, Slot, Stands};

/// Why an elaboration has no record: a part of it no record holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unrecorded(pub &'static str);

/// What a record read back names: each block by its number, and each
/// module of the run by its name.
pub struct Recorded<'a> {
    pub blocks: &'a [Arc<Block>],
    pub module: &'a dyn Fn(&str) -> Option<Arc<Module>>,
}

/// Writes the record of `elaborated`, each block it names as the number
/// `number` gives its address.
///
/// # Errors
///
/// Where the elaboration holds a part no record holds, or names a block
/// that has no number.
pub fn write(
    elaborated: &Elaborated,
    out: &mut ByteWriter,
    number: &dyn Fn(usize) -> Option<u32>,
) -> Result<(), Unrecorded> {
    let Elaborated {
        block,
        whole,
        exports,
        types,
        shapes,
        places,
        diagnostics,
        not_checked,
        reads,
        names_read,
        rules,
        roles,
        roles_read,
        instances,
        instances_failed,
        symbols,
        unsaid,
    } = elaborated;
    if !reads.is_empty() {
        return Err(Unrecorded("what the rules read of other blocks"));
    }
    if !symbols.is_empty() {
        return Err(Unrecorded("an external that crosses to C"));
    }
    let numbered = |block: &Arc<Block>| {
        number(Arc::as_ptr(block) as usize).ok_or(Unrecorded("a block with no number"))
    };
    let key = |(address, member): Key, out: &mut ByteWriter| {
        // The block in work is at the address zero, and is the number zero.
        let numbered = match address {
            0 => 0,
            _ => 1 + number(address).ok_or(Unrecorded("a slot of a block with no number"))?,
        };
        numbered.write(out);
        member.write(out);
        Ok(())
    };
    let slot = |(trait_, former): Slot, out: &mut ByteWriter| {
        key(trait_, out)?;
        key(former, out)
    };
    block.as_ref().map(numbered).transpose()?.write(out);
    whole.write(out);
    out.count(exports.len());
    for Export {
        name,
        statement,
        public,
        gives,
    } in exports
    {
        name.write(out);
        statement.write(out);
        public.write(out);
        match gives {
            Gives::Own(member) => {
                0u8.write(out);
                member.write(out);
            }
            Gives::Alias(stands) => {
                1u8.write(out);
                write_stands(stands, out, &numbered)?;
            }
        }
    }
    out.count(types.len());
    for (block, former, constructors) in types {
        numbered(block)?.write(out);
        former.write(out);
        constructors.write(out);
    }
    out.count(shapes.len());
    for shape in shapes {
        numbered(shape)?.write(out);
    }
    places.write(out);
    diagnostics.write(out);
    not_checked.write(out);
    out.count(names_read.len());
    for NameRead {
        module,
        name,
        found,
    } in names_read
    {
        module.name().to_owned().write(out);
        name.write(out);
        found.write(out);
    }
    let stated: Vec<Member> = rules.iter().map(|stood| stood.rule.lemma().1).collect();
    stated.write(out);
    roles.write(out);
    roles_read.write(out);
    out.count(instances.len());
    for (at, member) in instances {
        slot(*at, out)?;
        member.write(out);
    }
    out.count(instances_failed.len());
    for (at, name, statement) in instances_failed {
        match at {
            None => 0u8.write(out),
            Some(at) => {
                1u8.write(out);
                slot(*at, out)?;
            }
        }
        name.write(out);
        statement.write(out);
    }
    unsaid.write(out);
    Ok(())
}

fn write_stands(
    stands: &Stands,
    out: &mut ByteWriter,
    numbered: &dyn Fn(&Arc<Block>) -> Result<u32, Unrecorded>,
) -> Result<(), Unrecorded> {
    match stands {
        Stands::Member(block, member) => {
            0u8.write(out);
            numbered(block)?.write(out);
            member.write(out);
        }
        Stands::Module(module) => {
            1u8.write(out);
            module.name().to_owned().write(out);
        }
        Stands::Failed(failure) => {
            2u8.write(out);
            failure.write(out);
        }
    }
    Ok(())
}

/// Reads a record written by `write`, the block before it in its file
/// given `names`, in a run of the modules `program`, as an elaboration of
/// it would be given them.
///
/// # Errors
///
/// Where the bytes are not a record, or name a block or a module the run
/// does not have, or the rules asked again are not those written.
pub fn read(
    input: &mut ByteReader<'_>,
    recorded: &Recorded<'_>,
    (names, program): (&Names, &Program),
) -> Result<Elaborated, Damaged> {
    let block_of = |input: &mut ByteReader<'_>| -> Result<Arc<Block>, Damaged> {
        let number = u32::read(input)? as usize;
        recorded
            .blocks
            .get(number)
            .cloned()
            .ok_or(Damaged("a record names a block not read"))
    };
    let module_of = |input: &mut ByteReader<'_>| -> Result<Arc<Module>, Damaged> {
        let name = String::read(input)?;
        (recorded.module)(&name).ok_or(Damaged("a record names a module the run has not"))
    };
    let key = |input: &mut ByteReader<'_>| -> Result<Key, Damaged> {
        let address = match u32::read(input)? {
            0 => 0,
            number => {
                let block = recorded
                    .blocks
                    .get(number as usize - 1)
                    .ok_or(Damaged("a slot names a block not read"))?;
                Arc::as_ptr(block) as usize
            }
        };
        Ok((address, Member::read(input)?))
    };
    let slot =
        |input: &mut ByteReader<'_>| -> Result<Slot, Damaged> { Ok((key(input)?, key(input)?)) };
    let block = match u8::read(input)? {
        0 => None,
        1 => Some(block_of(input)?),
        _ => return Err(Damaged("an option neither none nor some")),
    };
    let whole = bool::read(input)?;
    let mut exports = Vec::new();
    for _ in 0..input.count()? {
        let name = String::read(input)?;
        let statement = u32::read(input)?;
        let public = bool::read(input)?;
        let gives = match u8::read(input)? {
            0 => Gives::Own(Option::read(input)?),
            1 => Gives::Alias(match u8::read(input)? {
                0 => Stands::Member(block_of(input)?, Member::read(input)?),
                1 => Stands::Module(module_of(input)?),
                2 => Stands::Failed(OnDisk::read(input)?),
                _ => return Err(Damaged("a name stands for nothing a name may")),
            }),
            _ => return Err(Damaged("a name is given nothing a name may be")),
        };
        exports.push(Export {
            name,
            statement,
            public,
            gives,
        });
    }
    let mut types = Vec::new();
    for _ in 0..input.count()? {
        types.push((block_of(input)?, Member::read(input)?, OnDisk::read(input)?));
    }
    let mut shapes = Vec::new();
    for _ in 0..input.count()? {
        shapes.push(block_of(input)?);
    }
    let places = OnDisk::read(input)?;
    let diagnostics = OnDisk::read(input)?;
    let not_checked = OnDisk::read(input)?;
    let mut names_read = Vec::new();
    for _ in 0..input.count()? {
        names_read.push(NameRead {
            module: module_of(input)?,
            name: String::read(input)?,
            found: OnDisk::read(input)?,
        });
    }
    let stated = Vec::<Member>::read(input)?;
    let rules = match (&block, stated.is_empty()) {
        (_, true) => Vec::new(),
        (None, false) => return Err(Damaged("a rule of no block")),
        (Some(block), false) => {
            let rules: Vec<_> = names
                .rules_stated(program, block, Limits::default())
                .into_iter()
                .filter_map(|(_, stood)| stood.ok())
                .collect();
            let again: Vec<Member> = rules.iter().map(|stood| stood.rule.lemma().1).collect();
            if again != stated {
                return Err(Damaged("the rules asked again are not those written"));
            }
            rules
        }
    };
    let roles = OnDisk::read(input)?;
    let roles_read = OnDisk::read(input)?;
    let mut instances = Vec::new();
    for _ in 0..input.count()? {
        instances.push((slot(input)?, Member::read(input)?));
    }
    let mut instances_failed = Vec::new();
    for _ in 0..input.count()? {
        let at = match u8::read(input)? {
            0 => None,
            1 => Some(slot(input)?),
            _ => return Err(Damaged("an option neither none nor some")),
        };
        instances_failed.push((at, String::read(input)?, u32::read(input)?));
    }
    let unsaid = OnDisk::read(input)?;
    Ok(Elaborated {
        block,
        whole,
        exports,
        types,
        shapes,
        places,
        diagnostics,
        not_checked,
        reads: Vec::new(),
        names_read,
        rules,
        roles,
        roles_read,
        instances,
        instances_failed,
        symbols: Vec::new(),
        unsaid,
    })
}
