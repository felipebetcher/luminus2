//! The record of a base checked by the elaborator's core: every block the
//! check froze, and the record of each block of each module
//! (`luminus_names`, `record.rs`), so that a later run takes the modules
//! from it in place of elaborating them (`Base::from_record`).
//!
//! The record is the blocks, each once, every block written after those
//! it imports, each import by the number of its block; then each module
//! by its name, with the text it was checked from and the records of its
//! blocks in the order of the file. A run that takes it reads the blocks
//! first, in order, and then each module's records where its file is
//! checked, on that file's thread, the names and the modules before each
//! block given to its record as they are to an elaboration. Then the
//! modules, their names and what each file reports are made by the code
//! that makes them from an elaboration, from the same values: so a base
//! taken from a record is the base checked, and whoever keeps the bytes
//! keys them by the compiler that wrote them and the files of the base
//! (`luminus_cache`).
//!
//! A module whose text is not the one written, or a record that reads
//! as no record, is damaged, and the run that takes it gives no base.
//!
//! A run that takes a record may elaborate a block again beside it, to
//! see what the elaboration says and trace it: what it says is given
//! back (`Again`), and the run goes on from the record.
//!
//! Time: O(the bytes) to write, and to read the blocks; the records of
//! a module are read where its file is checked. Space: the blocks and
//! the bytes of the records.

use std::sync::Arc;

use luminus_diagnostics::{Diagnostic, Location};
use luminus_names::{Elaborated, Gives, Stands, Unrecorded, Unsaid};
use luminus_structures::{ByteReader, ByteWriter, Damaged, Map, OnDisk};
use luminus_terms::Block;

use crate::Sources;

/// What one file's check gives the record besides its module.
#[derive(Default)]
pub(crate) struct Recording {
    /// Each block's elaboration, in the order of the file, where the run
    /// keeps them for a record.
    pub(crate) kept: Vec<Elaborated>,
    /// What each block elaborated again beside its record said.
    pub(crate) again: Vec<Again>,
    /// Why the file's records could not be taken.
    pub(crate) damaged: Option<Damaged>,
}

/// What a block of a base elaborated again beside its record says, and
/// whether it says what its record says.
pub struct Again {
    /// The module of the block, and the first name it writes.
    pub module: String,
    pub name: String,
    pub diagnostics: Vec<Diagnostic<Location>>,
    pub unsaid: Vec<Unsaid<Location>>,
    /// Whether every statement of the block stood.
    pub whole: bool,
    /// Whether it says what its record says: the same diagnostics, the
    /// same faults no diagnostic says, and whether it stood.
    pub same: bool,
}

/// A record read: its blocks, and the records of each module by its
/// name, with the text it was checked from.
pub(crate) struct Record<'b> {
    pub(crate) blocks: Vec<Arc<Block>>,
    modules: Map<String, (String, &'b [u8])>,
}

impl<'b> Record<'b> {
    /// Reads the blocks of a record and finds the records of its modules.
    pub(crate) fn read(bytes: &'b [u8]) -> Result<Self, Damaged> {
        let mut input = ByteReader::new(bytes);
        let count = input.count()?;
        let mut blocks: Vec<Arc<Block>> = Vec::with_capacity(count);
        for _ in 0..count {
            let block = Block::read(&mut input, &blocks)?;
            blocks.push(Arc::new(block));
        }
        let mut modules = Map::default();
        for _ in 0..input.count()? {
            let name = String::read(&mut input)?;
            let text = String::read(&mut input)?;
            let length = input.count()?;
            let records = input.bytes(length)?;
            if modules.insert(name, (text, records)).is_some() {
                return Err(Damaged("a module twice in a record"));
            }
        }
        if !input.is_done() {
            return Err(Damaged("bytes past the end of a record"));
        }
        Ok(Self { blocks, modules })
    }

    /// The records of the blocks of a module, where the module was
    /// checked from this text.
    pub(crate) fn module(&self, name: &str, text: &str) -> Result<&'b [u8], Damaged> {
        match self.modules.get(name) {
            Some((written, records)) if written == text => Ok(records),
            Some(_) => Err(Damaged("a module of the record has another text")),
            None => Err(Damaged("a module the record has not")),
        }
    }
}

/// Writes the record of a base: the files in the order of its run, each
/// with what its check kept, those with a module.
pub(crate) fn write(
    sources: &Sources,
    files: &[(luminus_diagnostics::File, &Recording)],
) -> Result<Vec<u8>, Unrecorded> {
    let mut numbers: Map<usize, u32> = Map::default();
    let mut blocks: Vec<Arc<Block>> = Vec::new();
    for (_, recording) in files {
        for elaborated in &recording.kept {
            for block in named(elaborated) {
                number(block, &mut numbers, &mut blocks);
            }
        }
    }
    let address = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
    let mut out = ByteWriter::new();
    out.count(blocks.len());
    for block in &blocks {
        block.write(&mut out, &|import| numbers[&address(import)]);
    }
    out.count(files.len());
    for (file, recording) in files {
        sources.module(*file).to_owned().write(&mut out);
        sources.tree(*file).text().to_owned().write(&mut out);
        let mut records = ByteWriter::new();
        records.count(recording.kept.len());
        for elaborated in &recording.kept {
            luminus_names::write_record(elaborated, &mut records, &|address| {
                numbers.get(&address).copied()
            })?;
        }
        let records = records.finish();
        out.count(records.len());
        out.bytes(&records);
    }
    Ok(out.finish())
}

/// The blocks an elaboration names: its own, those of its `type`s and
/// shapes, and the blocks of what its names stand for.
fn named(elaborated: &Elaborated) -> impl Iterator<Item = &Arc<Block>> {
    let aliases = elaborated
        .exports
        .iter()
        .filter_map(|export| match &export.gives {
            Gives::Alias(Stands::Member(block, _)) => Some(block),
            _ => None,
        });
    elaborated
        .block
        .iter()
        .chain(elaborated.types.iter().map(|(block, _, _)| block))
        .chain(&elaborated.shapes)
        .chain(aliases)
}

/// Numbers a block and every block it reaches through its imports that
/// has no number yet, each after those it imports, with a stack of its
/// own: a chain of imports may be as long as the blocks of the base.
fn number(root: &Arc<Block>, numbers: &mut Map<usize, u32>, blocks: &mut Vec<Arc<Block>>) {
    let address = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
    let mut work = vec![(Arc::clone(root), false)];
    while let Some((block, imports_numbered)) = work.pop() {
        if numbers.contains_key(&address(&block)) {
            continue;
        }
        if imports_numbered {
            let count = u32::try_from(blocks.len()).expect("fewer than 2^32 blocks");
            numbers.insert(address(&block), count);
            blocks.push(block);
            continue;
        }
        let imports: Vec<Arc<Block>> = block
            .imports()
            .filter(|import| !numbers.contains_key(&address(import)))
            .cloned()
            .collect();
        work.push((block, true));
        work.extend(imports.into_iter().map(|import| (import, false)));
    }
}
