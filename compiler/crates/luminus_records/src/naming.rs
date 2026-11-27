//! How a record names a block of another run, and how a run finds it.
//!
//! A block of a module is named by the module, the first name of a
//! member it exports, and how many blocks of the module before it have
//! that name (`luminus_elaborator`, `Names::block_name`). This is the
//! stable path rustc names an item by across sessions, a path of names
//! with a disambiguator for siblings of one name (`DefPathHash`,
//! rustc-dev-guide, "Incremental compilation in detail"), and Lean names
//! a constant by its `Name`. A block that is its shape, a `type` nothing
//! binds, belongs to no module, and is named by what it is: the BLAKE3
//! hash of its bytes with the names of the blocks it imports, as Unison
//! names a definition by the hash of its tree. A member is its block and
//! its number there.
//!
//! In one run no two blocks have one name, so two names name one member
//! exactly where they are equal, in every run: a record that names a
//! member by name keeps what the identity of members decides, as which
//! mentions are one, with no read of its own.
//!
//! Naming a block of a module, and finding one, is O(1) expected through
//! the names of its file, or O(log32) of the blocks of the run for
//! another module. A shape is named once, in O(its words and those of
//! the shapes it imports), and kept by its address with the block, which
//! keeps the address its own; it is found by its name in O(1) expected.

use std::sync::Arc;

use luminus_elaborator::{Names, Program, shape_key_of};
use luminus_structures::Map;
use luminus_terms::Block;

use crate::words::{In, Out, Unreadable};

/// The name of a block that another run finds it by.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum BlockName {
    /// A block of a module: the module, the first name of a member it
    /// exports, and how many blocks of the module before it have it.
    Module {
        module: Box<str>,
        first: Box<str>,
        ordinal: u32,
    },
    /// The block of a shape, by the hash of what it is.
    Shape([u8; 32]),
}

impl std::fmt::Display for BlockName {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Module {
                module,
                first,
                ordinal,
            } => write!(formatter, "the block `{first}` {ordinal} of `{module}`"),
            Self::Shape(hash) => write!(
                formatter,
                "the shape {:02x}{:02x}{:02x}{:02x}",
                hash[0], hash[1], hash[2], hash[3]
            ),
        }
    }
}

impl BlockName {
    pub(crate) fn write(&self, out: &mut Out) {
        match self {
            Self::Module {
                module,
                first,
                ordinal,
            } => {
                out.word(0);
                out.text(module);
                out.text(first);
                out.word(*ordinal);
            }
            Self::Shape(hash) => {
                out.word(1);
                out.bytes(hash);
            }
        }
    }

    pub(crate) fn read(from: &mut In<'_>) -> Result<Self, Unreadable> {
        Ok(match from.word()? {
            0 => Self::Module {
                module: from.text()?.into(),
                first: from.text()?.into(),
                ordinal: from.word()?,
            },
            1 => Self::Shape(from.bytes()?.try_into().map_err(|_| Unreadable)?),
            _ => return Err(Unreadable),
        })
    }
}

/// Where a block is named and found: the names of the file in work as
/// they stand, and the modules of the run it sees.
#[derive(Clone, Copy)]
pub struct Scope<'a> {
    pub names: &'a Names,
    pub program: &'a Program,
}

/// The shapes a run has named, each by its address and by its name.
#[derive(Default)]
pub struct Naming {
    /// The name of each shape named, by its address, with the block.
    named: Map<usize, ([u8; 32], Arc<Block>)>,
    /// Each shape named, by its name.
    shapes: Map<[u8; 32], Arc<Block>>,
}

impl Naming {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The name of a block, where the scope names it: a block of a file
    /// of the run, or a shape named before or that a file of the run
    /// writes. A shape the block in work set apart is named by `shape`.
    pub fn name(&mut self, block: &Arc<Block>, scope: Scope<'_>) -> Option<BlockName> {
        if let Some((hash, _)) = self.named.get(&(Arc::as_ptr(block) as usize)) {
            return Some(BlockName::Shape(*hash));
        }
        let in_module = |names: &Names| {
            names
                .block_name(block)
                .map(|(first, ordinal)| BlockName::Module {
                    module: names.module_name().into(),
                    first: first.into(),
                    ordinal,
                })
        };
        if let Some(name) = in_module(scope.names) {
            return Some(name);
        }
        if let Some(module) = scope.program.home_of(block) {
            return in_module(module.names());
        }
        let key = Self::shape_key(block, scope)?;
        self.shape(block, &key, scope).map(BlockName::Shape)
    }

    /// What the file that writes a shape adds to its key
    /// (`luminus_elaborator::shape_key_of`), where a file of the scope
    /// writes it.
    fn shape_key(block: &Arc<Block>, scope: Scope<'_>) -> Option<Vec<u8>> {
        let former = block.member(0)?;
        let names = if scope.names.writes_shape(block) {
            scope.names
        } else {
            scope.program.writer_of_shape(block)?.names()
        };
        Some(shape_key_of(names.constructors_of(block, former)?))
    }

    /// The name of a block that is its shape, with what its writer adds
    /// to its key, made once: the hash of its bytes, each import written
    /// as its number, of the name of each block it imports with the
    /// member, and of the key. None where a block it imports has no
    /// name. The shapes it imports are named first, with a stack of its
    /// own.
    pub fn shape(&mut self, block: &Arc<Block>, key: &[u8], scope: Scope<'_>) -> Option<[u8; 32]> {
        let mut stack = vec![(Arc::clone(block), key.to_vec())];
        while let Some((top, key)) = stack.last() {
            let address = Arc::as_ptr(top) as usize;
            if self.named.contains_key(&address) {
                stack.pop();
                continue;
            }
            let mut imports = Vec::new();
            let bytes = top.to_bytes(|imported, member| {
                imports.push((Arc::clone(imported), member));
                u32::try_from(imports.len() - 1).expect("a block holds fewer than 2^24 imports")
            });
            // A shape it imports that is not named yet is named first.
            let unnamed = imports.iter().find(|(imported, _)| {
                !self.named.contains_key(&(Arc::as_ptr(imported) as usize))
                    && scope.names.block_name(imported).is_none()
                    && scope.program.home_of(imported).is_none()
            });
            if let Some((imported, _)) = unnamed {
                // Shapes import only blocks frozen before them, so none
                // is met again on the stack.
                if stack.iter().any(|(open, _)| Arc::ptr_eq(open, imported)) {
                    return None;
                }
                let key = Self::shape_key(imported, scope)?;
                stack.push((Arc::clone(imported), key));
                continue;
            }
            let mut out = Out::default();
            out.text("a shape");
            out.bytes(&bytes);
            out.bytes(key);
            for (imported, member) in &imports {
                self.name(imported, scope)?.write(&mut out);
                out.word(member.index() as u32);
            }
            let hash = *blake3::hash(&out.0).as_bytes();
            let (top, _) = stack.pop().expect("the top is on the stack");
            self.shapes.entry(hash).or_insert_with(|| Arc::clone(&top));
            self.named.insert(address, (hash, top));
        }
        self.named
            .get(&(Arc::as_ptr(block) as usize))
            .map(|(hash, _)| *hash)
    }

    /// The block of a name, where the scope holds one.
    #[must_use]
    pub fn find(&self, name: &BlockName, scope: Scope<'_>) -> Option<Arc<Block>> {
        match name {
            BlockName::Module {
                module,
                first,
                ordinal,
            } => {
                let names = if scope.names.module_name() == &**module {
                    scope.names
                } else {
                    scope.program.module_named(module)?.names()
                };
                names.block_named(first, *ordinal).cloned()
            }
            BlockName::Shape(hash) => self.shapes.get(hash).cloned(),
        }
    }
}
