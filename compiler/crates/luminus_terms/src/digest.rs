//! What a term of a frozen block is, as a digest of 32 bytes: the same
//! for a term of the same structure and sites in any block and any run,
//! where each import it mentions is given the same digest.
//!
//! The digest of a node at a start is the hash of its head, of the
//! words of its record with each child and each name left out, of the
//! text of each name (`share.rs`, `name_words`), of the digest of each
//! child at its start, and for a mention or a sort with a site, of the
//! site there. A mention of an import is hashed as the digest its caller
//! gives the import, a name another run finds the member by, never as
//! the slot, which numbers the imports of one block. A node with no site
//! below it is one digest at every start. A frozen block holds each
//! structure once (`share.rs`) and a term reached again holds the start
//! of its sites, so each pair of a node and a start is hashed once, and
//! a term costs its nodes and its sites, never its size written out as a
//! tree: Merkle hashing over the shared structure, as a hash-consed term
//! is keyed by its children's keys. The walk keeps a stack of its own.
//!
//! The hash is the caller's, so this crate depends on none.
//!
//! Time: O(the pairs of a node and a start the term reaches that no
//! earlier digest of the same `Digests` reached), each hashing its
//! record. Space: one entry for each such pair.

use luminus_structures::{Id, Map};

use crate::block::Block;
use crate::form::{Target, Term};
use crate::store::{Node, Tag, default_word, unpack_target};

/// A digest of 32 bytes.
pub type Digest = [u8; 32];

/// The digests of the terms of one block found so far, by node and
/// start.
#[derive(Default)]
pub struct Digests {
    found: Map<(u32, u32), Digest>,
}

impl Digests {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// How many pairs of a node and a start were hashed.
    #[must_use]
    pub fn len(&self) -> usize {
        self.found.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.found.is_empty()
    }
}

/// A node being hashed: its children at their starts, and how many are
/// done.
struct Open {
    key: (u32, u32),
    words: Vec<u8>,
    children: Vec<(u32, u32)>,
    next: usize,
}

impl Block {
    /// The digest of a term of the block. `imports` is the digest of
    /// each slot of the block's imports, `hash` the hash of bytes.
    ///
    /// # Panics
    ///
    /// When `imports` holds fewer digests than the block imports.
    pub fn digest(
        &self,
        term: Term,
        imports: &[Digest],
        hash: &dyn Fn(&[u8]) -> Digest,
        digests: &mut Digests,
    ) -> Digest {
        let root = self.key(term.0, term.1);
        if let Some(digest) = digests.found.get(&root) {
            return *digest;
        }
        let mut stack = vec![self.open(root, imports)];
        loop {
            let top = stack.last_mut().expect("the root is open");
            if let Some(&child) = top.children.get(top.next) {
                match digests.found.get(&child) {
                    Some(digest) => {
                        top.words.extend_from_slice(digest);
                        top.next += 1;
                    }
                    None => {
                        let open = self.open(child, imports);
                        stack.push(open);
                    }
                }
                continue;
            }
            let open = stack.pop().expect("the root is open");
            let digest = hash(&open.words);
            digests.found.insert(open.key, digest);
            match stack.last_mut() {
                None => return digest,
                Some(parent) => {
                    parent.words.extend_from_slice(&digest);
                    parent.next += 1;
                }
            }
        }
    }

    /// A node and the start its digest is kept at: zero where no site is
    /// below it.
    fn key(&self, node: Id<Node>, start: u32) -> (u32, u32) {
        let store = &self.store;
        let value = store.nodes[node];
        let sited = match value.tag() {
            Tag::Mention | Tag::Sort => value.payload != 0,
            _ => store
                .offset_starts
                .get(node.index())
                .is_some_and(|&start| start != 0),
        };
        (node.word(), if sited { start } else { 0 })
    }

    /// The bytes of a node at a start, but its children, and its
    /// children at their starts.
    fn open(&self, key: (u32, u32), imports: &[Digest]) -> Open {
        let store = &self.store;
        let id = Id::from_word(key.0).expect("a key names a node");
        let node = store.nodes[id];
        let mut words = Vec::new();
        let mut children = Vec::new();
        let word = |words: &mut Vec<u8>, value: u32| words.extend_from_slice(&value.to_le_bytes());
        match node.tag() {
            Tag::Mention => {
                match unpack_target(node.field()) {
                    Target::Own(member) => {
                        word(&mut words, Tag::Mention as u32);
                        word(&mut words, 0);
                        word(&mut words, member.0);
                    }
                    Target::Imported(import) => {
                        word(&mut words, Tag::Mention as u32);
                        word(&mut words, 1);
                        words.extend_from_slice(&imports[import.index()]);
                    }
                }
                Self::site(store, node, key.1, &mut words);
            }
            Tag::Sort => {
                word(&mut words, node.head);
                Self::site(store, node, key.1, &mut words);
            }
            Tag::Variable | Tag::Unknown => {
                word(&mut words, node.head);
                word(&mut words, node.payload);
            }
            _ => {
                word(&mut words, node.head);
                let extra = store.words(node);
                let length = crate::share::record_length(node, extra);
                let mut record = extra[..length].to_vec();
                let (found, _) = crate::share::children(node, extra);
                let offsets = store.offsets_of(id, key.1);
                for child in &found {
                    let at = child.at as usize;
                    let child_word = if child.packed {
                        let child_word = default_word(record[at]) - 1;
                        record[at] &= 15;
                        child_word
                    } else {
                        let child_word = record[at];
                        record[at] = 0;
                        child_word
                    };
                    let child_id = Id::from_word(child_word).expect("a child is a node");
                    let start = offsets.of(child.ordinal as usize);
                    children.push(self.key(child_id, start));
                }
                // A name is hashed as its text, never as its number in
                // the block's table, which another block numbers otherwise.
                let names = crate::share::name_words(node, extra);
                for &at in &names {
                    record[at] = 0;
                }
                word(&mut words, length as u32);
                for value in record {
                    word(&mut words, value);
                }
                for &at in &names {
                    match Id::from_word(extra[at]) {
                        None => word(&mut words, u32::MAX),
                        Some(name) => {
                            let text = store.names.text(name);
                            word(&mut words, text.len() as u32);
                            words.extend_from_slice(text.as_bytes());
                        }
                    }
                }
            }
        }
        Open {
            key,
            words,
            children,
            next: 0,
        }
    }

    /// Whether a mention or a sort has a site, and the site.
    fn site(store: &crate::store::Store, node: Node, start: u32, words: &mut Vec<u8>) {
        if node.payload == 0 {
            words.extend_from_slice(&0u32.to_le_bytes());
        } else {
            words.extend_from_slice(&1u32.to_le_bytes());
            words.extend_from_slice(&store.site_words[start as usize].to_le_bytes());
        }
    }
}
