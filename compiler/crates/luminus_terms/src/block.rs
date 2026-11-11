//! A frozen block: the members of one block of the program and their terms,
//! final and shared.
//!
//! A block holds no number of the run. It names a member of another block
//! by a slot of its own table of imports, which holds that block; a name by
//! its own table of names; a site by its own count. So a block and all it
//! mentions are read from any thread with no lock, and nothing in it has to
//! change for it to be written to disk or read in another run.
//!
//! Freezing copies what the declarations reach, children before parents,
//! and numbers terms, imports, names and sites by first appearance, so two
//! builders that wrote the same block freeze to the same words. It is
//! O(terms reached) in time, and in space the block plus one word for each
//! term of the builder.

use std::fmt;
use std::sync::Arc;

use luminus_structures::{Id, Name};

use crate::builder::TermBuilder;
use crate::form::{Declaration, Import, Member, Term, Unknown};
use crate::store::{
    APPLICATION, BRANCH, Entry, FUNCTION, FUNCTION_TYPE, MATCH, MENTION, Node, SORT, Store,
    UNKNOWN, VARIABLE,
};

pub struct Block {
    pub(crate) store: Store,
}

impl Block {
    /// The members, in the order they were reserved.
    pub fn members(&self) -> impl Iterator<Item = Member> + use<> {
        (0..self.store.members.len() as u32).map(Member)
    }

    /// The block and the member a slot of the table of imports names.
    #[must_use]
    pub fn imported(&self, import: Import) -> (&Block, Member) {
        let (block, member) = &self.store.imports[import.index()];
        (block, *member)
    }

    /// The blocks this one mentions, once for each member mentioned.
    pub fn imports(&self) -> impl Iterator<Item = &Arc<Block>> {
        self.store.imports.iter().map(|(block, _)| block)
    }

    /// How many sites the mentions and the sorts of the block write.
    #[must_use]
    pub fn sites(&self) -> u32 {
        self.store.sites
    }

    #[must_use]
    pub fn name(&self, name: Name) -> &str {
        self.store.names.text(name)
    }
}

impl fmt::Debug for Block {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Block")
            .field("members", &self.store.members.len())
            .field("terms", &self.store.nodes.len())
            .finish()
    }
}

/// Why a builder does not freeze.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FreezeError {
    /// A member was reserved and never declared.
    Undeclared(Member),
    /// A declaration reaches an unknown.
    Unsolved(Unknown),
    /// A term of a declaration mentions a binder outside it.
    Open(Member),
}

impl TermBuilder {
    /// The block of what was declared.
    ///
    /// # Errors
    ///
    /// When a member is not declared, or a declaration reaches an unknown
    /// or is not closed.
    pub fn freeze(self) -> Result<Block, FreezeError> {
        let mut freezer = Freezer {
            from: &self.store,
            to: Store::new(),
            terms: vec![0; self.store.nodes.len()],
            imports: vec![None; self.store.imports.len()],
            names: Vec::new(),
            sites: vec![0; self.store.sites as usize],
            heights: Vec::new(),
        };
        for (index, entry) in self.store.members.iter().enumerate() {
            let member = Member(index as u32);
            let entry = entry.as_ref().ok_or(FreezeError::Undeclared(member))?;
            let mut root = |term: Term| {
                if self.store.free_range(term.0) != 0 {
                    return Err(FreezeError::Open(member));
                }
                freezer.copy(term.0).map(Term)
            };
            let (declaration, height) = match entry.declaration {
                Declaration::Definition { type_, body } => {
                    let (type_, body) = (root(type_)?, root(body)?);
                    let height = freezer.heights[body.0.index()].saturating_add(1);
                    (Declaration::Definition { type_, body }, height)
                }
                Declaration::External { type_ } => (
                    Declaration::External {
                        type_: root(type_)?,
                    },
                    0,
                ),
                Declaration::Former { type_ } => (
                    Declaration::Former {
                        type_: root(type_)?,
                    },
                    0,
                ),
                Declaration::Constructor {
                    type_,
                    former,
                    number,
                } => (
                    Declaration::Constructor {
                        type_: root(type_)?,
                        former,
                        number,
                    },
                    0,
                ),
            };
            freezer.to.members.push(Some(Entry {
                declaration,
                constructors: entry.constructors.clone(),
                height,
            }));
        }
        Ok(Block { store: freezer.to })
    }
}

struct Freezer<'b> {
    from: &'b Store,
    to: Store,
    /// For each term of the builder, the word of its copy, or zero.
    terms: Vec<u32>,
    imports: Vec<Option<Import>>,
    /// For each name of the builder, the word of its copy, or zero.
    names: Vec<u32>,
    /// For each site of the builder, the word of its copy, or zero.
    sites: Vec<u32>,
    /// For each term of the block, the greatest height of the definitions
    /// of other blocks it mentions.
    heights: Vec<u32>,
}

impl Freezer<'_> {
    /// Copies a term, or a branch, and all it reaches; the stack stands for
    /// the recursion, so a deep term costs no depth.
    fn copy(&mut self, root: Id<Node>) -> Result<Id<Node>, FreezeError> {
        let mut stack = vec![(root, false)];
        while let Some((node, children_copied)) = stack.pop() {
            if self.terms[node.index()] != 0 {
                continue;
            }
            if children_copied {
                self.emit(node)?;
            } else {
                stack.push((node, true));
                let first = stack.len();
                self.children(node, |child| stack.push((child, false)));
                stack[first..].reverse();
            }
        }
        Ok(self.copied(root.word()))
    }

    fn children(&self, node: Id<Node>, mut child: impl FnMut(Id<Node>)) {
        let node = self.from.nodes[node];
        let extra = &self.from.extra[node.payload as usize..];
        let mut word = |word: u32| {
            if let Some(id) = Id::from_word(word) {
                child(id);
            }
        };
        match node.tag() {
            APPLICATION => {
                word(extra[0]);
                extra[2..2 + extra[1] as usize]
                    .iter()
                    .copied()
                    .for_each(word);
            }
            FUNCTION_TYPE | FUNCTION => {
                for binder in extra[2..2 + 3 * (extra[0] >> 2) as usize].chunks(3) {
                    word(binder[0]);
                    word((binder[2] >> 3).saturating_sub(1));
                }
                word(extra[1]);
            }
            BRANCH => word(extra[1]),
            MATCH => {
                word(extra[0]);
                word(extra[1]);
                extra[3..3 + extra[2] as usize]
                    .iter()
                    .copied()
                    .for_each(word);
            }
            _ => {}
        }
    }

    /// The word of the copy of a child, where zero stands for none.
    fn copied(&self, word: u32) -> Id<Node> {
        Id::from_word(self.terms[word as usize - 1]).expect("children are copied before parents")
    }

    fn copied_or_none(&self, word: u32) -> u32 {
        if word == 0 {
            0
        } else {
            self.copied(word).word()
        }
    }

    fn height(&self, word: u32) -> u32 {
        Id::<Node>::from_word(word).map_or(0, |id| self.heights[id.index()])
    }

    fn emit(&mut self, from: Id<Node>) -> Result<(), FreezeError> {
        let node = self.from.nodes[from];
        let extra = &self.from.extra[node.payload as usize..];
        let start = self.to.extra.len();
        let mut height = 0;
        let mut copy = node;
        match node.tag() {
            VARIABLE => {}
            MENTION => {
                let mut field = node.field();
                if field & 1 == 1 {
                    let slot = (field >> 1) as usize;
                    let (block, member) = &self.from.imports[slot];
                    let import = match self.imports[slot] {
                        Some(import) => import,
                        None => {
                            let import = Import(self.to.imports.len() as u32);
                            self.to.imports.push((Arc::clone(block), *member));
                            self.imports[slot] = Some(import);
                            import
                        }
                    };
                    field = import.0 << 1 | 1;
                    height = crate::Read::height(&**block, *member);
                }
                copy = Node::new(MENTION, field, self.site(node.payload));
            }
            SORT => copy = Node::new(SORT, node.field(), self.site(node.payload)),
            UNKNOWN => return Err(FreezeError::Unsolved(Unknown(node.payload))),
            APPLICATION => {
                let words = &extra[..2 + extra[1] as usize];
                for (position, &word) in words.iter().enumerate() {
                    if position == 1 {
                        self.to.extra.push(word);
                    } else {
                        let child = self.copied(word).word();
                        height = height.max(self.height(child));
                        self.to.extra.push(child);
                    }
                }
            }
            FUNCTION_TYPE | FUNCTION => {
                let inside = self.copied(extra[1]).word();
                height = self.height(inside);
                self.to.extra.push(extra[0]);
                self.to.extra.push(inside);
                for binder in extra[2..2 + 3 * (extra[0] >> 2) as usize].chunks(3) {
                    let type_ = self.copied(binder[0]).word();
                    let default = match binder[2] >> 3 {
                        kind @ (0 | 1) => kind,
                        given => self.copied(given - 1).word() + 1,
                    };
                    height = height
                        .max(self.height(type_))
                        .max(self.height(default.saturating_sub(1)));
                    let name = self.name(binder[1]);
                    self.to
                        .extra
                        .extend([type_, name, binder[2] & 7 | default << 3]);
                }
            }
            BRANCH => {
                let body = self.copied(extra[1]).word();
                height = self.height(body);
                self.to.extra.push(extra[0]);
                self.to.extra.push(body);
                for &name in &extra[2..2 + extra[0] as usize] {
                    let name = self.name(name);
                    self.to.extra.push(name);
                }
            }
            MATCH => {
                let words = &extra[..3 + extra[2] as usize];
                for (position, &word) in words.iter().enumerate() {
                    if position == 2 {
                        self.to.extra.push(word);
                    } else {
                        let child = self.copied_or_none(word);
                        height = height.max(self.height(child));
                        self.to.extra.push(child);
                    }
                }
            }
            _ => unreachable!("a node has one of the tags"),
        }
        if start != self.to.extra.len() {
            copy.payload = start as u32;
        }
        let to = self.to.nodes.push(copy);
        self.heights.push(height);
        self.terms[from.index()] = to.word();
        Ok(())
    }

    fn site(&mut self, word: u32) -> u32 {
        if word == 0 {
            return 0;
        }
        let copy = &mut self.sites[word as usize - 1];
        if *copy == 0 {
            self.to.sites += 1;
            *copy = self.to.sites;
        }
        *copy
    }

    fn name(&mut self, word: u32) -> u32 {
        let Some(name) = Id::from_word(word) else {
            return 0;
        };
        if self.names.len() < word as usize {
            self.names.resize(word as usize, 0);
        }
        if self.names[word as usize - 1] == 0 {
            let text = self.from.names.text(name);
            self.names[word as usize - 1] = self.to.names.name(text).word();
        }
        self.names[word as usize - 1]
    }
}
