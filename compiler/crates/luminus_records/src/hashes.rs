//! The hash of each part of a member a rule reads (`luminus_kernel`,
//! `Part`), the same in every run and for every block of the same shape.
//!
//! A part's hash is BLAKE3 over what the part is, a mention of another
//! block written as the hash of the name another run finds its member
//! by (`naming.rs`), never as the slot that numbers it in one block: so
//! two hashes agree exactly where the parts read the same members and
//! say the same of them, which is what rustc's fingerprint of a query
//! result is, a `DefId` in it hashed as its stable `DefPathHash`
//! (rustc-dev-guide, "Incremental compilation in detail", Fingerprints).
//!
//! - `Kind` is everything of the member but its terms: its declaration
//!   with no type and no body, its constructors, its height, where it
//!   was written and all its block states of it (`Block::entry_bytes`).
//!   A rule that reads which member it is reads no more than this.
//! - `Type` and `Body` are the digest of the term (`Block::digest`), over
//!   the shared structure, each node at each start hashed once for the
//!   block, so every part of a block costs its nodes once together.
//! - `Constructors` is the list of the members that are the former's
//!   constructors; each read of one of them is a read of its own.
//! - `Acts` is whether the member acts, and its rank.
//! - `Rules` is not a part of the block: the rules on a head are the
//!   module's (`reads.rs`).
//!
//! The hashes of a block are made the first time a part of it is asked,
//! and kept with the block, which keeps its address its own.
//!
//! Time: a part costs the words of its entry, or the nodes and sites of
//! its term that no part of the block asked before; the names of the
//! block's imports are hashed once for the block. Space: a digest for
//! each pair of a node and a start reached, and one for each part asked.

use std::sync::Arc;

use luminus_kernel::Part;
use luminus_structures::Map;
use luminus_terms::{Acts, Block, Declaration, Digest, Digests, Member, Read as _};

use crate::naming::{Naming, Scope};
use crate::words::Out;

/// The hashes of the parts of the blocks asked so far, by the address of
/// each block.
#[derive(Default)]
pub struct Hashes {
    blocks: Map<usize, Hashed>,
    /// The pairs of a node and a start hashed, of every block.
    nodes: usize,
}

/// The hashes of one block.
struct Hashed {
    /// The block, which keeps its address its own.
    block: Arc<Block>,
    /// The hash of the name of each slot of its imports with the member.
    imports: Vec<Digest>,
    digests: Digests,
    parts: Map<(u32, Part), Digest>,
}

fn hash(bytes: &[u8]) -> Digest {
    *blake3::hash(bytes).as_bytes()
}

impl Hashes {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// How many pairs of a node and a start were hashed, of every block.
    #[must_use]
    pub fn nodes_hashed(&self) -> usize {
        self.nodes
    }

    /// How many pairs of a node and a start of a block were hashed for
    /// its parts.
    #[must_use]
    pub fn hashed(&self, block: &Arc<Block>) -> usize {
        self.blocks
            .get(&(Arc::as_ptr(block) as usize))
            .map_or(0, |hashed| hashed.digests.len())
    }

    /// The hash of a part of a member of a block; none where a block it
    /// imports has no name, or for the rules on it, which are no part of
    /// the block.
    pub fn part(
        &mut self,
        block: &Arc<Block>,
        member: Member,
        part: Part,
        naming: &mut Naming,
        scope: Scope<'_>,
    ) -> Option<Digest> {
        let address = Arc::as_ptr(block) as usize;
        if !self.blocks.contains_key(&address) {
            let mut imports = Vec::new();
            for (imported, of) in block.imported_members() {
                let mut out = Out::default();
                naming.name(imported, scope)?.write(&mut out);
                out.word(of.index() as u32);
                imports.push(hash(&out.0));
            }
            self.blocks.insert(
                address,
                Hashed {
                    block: Arc::clone(block),
                    imports,
                    digests: Digests::new(),
                    parts: Map::default(),
                },
            );
        }
        let hashed = self.blocks.get_mut(&address)?;
        let key = (member.index() as u32, part);
        if let Some(digest) = hashed.parts.get(&key) {
            return Some(*digest);
        }
        let before = hashed.digests.len();
        let digest = hashed.make(member, part);
        let hashed_now = hashed.digests.len() - before;
        if let Some(digest) = digest {
            hashed.parts.insert(key, digest);
        }
        self.nodes += hashed_now;
        digest
    }
}

impl Hashed {
    fn make(&mut self, member: Member, part: Part) -> Option<Digest> {
        let block = &self.block;
        let mut out = Out::default();
        match part {
            Part::Kind => {
                let mut named = Vec::new();
                let bytes = block.entry_bytes(member, &mut |import| {
                    named.push(self.imports[import.index()]);
                    named.len() as u32 - 1
                })?;
                out.text("kind");
                out.bytes(&bytes);
                for digest in named {
                    out.0.extend_from_slice(&digest);
                }
            }
            Part::Type | Part::Body => {
                let declaration = block.declaration(member)?;
                let term = match (part, declaration) {
                    (Part::Type, declaration) => Some(declaration.type_()),
                    (_, Declaration::Definition { body, .. }) => Some(body),
                    _ => None,
                };
                out.text(if part == Part::Type { "type" } else { "body" });
                if let Some(term) = term {
                    let digest = block.digest(term, &self.imports, &hash, &mut self.digests);
                    out.0.extend_from_slice(&digest);
                }
            }
            Part::Constructors => {
                out.text("constructors");
                let constructors = block.constructors(member);
                out.count(constructors.len());
                for constructor in constructors {
                    out.word(constructor.index() as u32);
                }
            }
            Part::Acts => {
                out.text("acts");
                out.word(match block.stated(member).map(|stated| stated.acts) {
                    None | Some(Acts::No) => 0,
                    Some(Acts::Yes { rank }) => rank.get(),
                });
            }
            Part::Rules => return None,
        }
        Some(hash(&out.0))
    }
}
