//! A frozen block written back into a builder, with each site in its
//! node again, for a check of its terms that holds nothing of the check
//! that wrote it (the experiment of `scratchpad/specification/map/
//! recheck.json`).
//!
//! The copy undoes `share.rs`: each term of the block, a structure and
//! where its sites start, is one node of the builder, its children read
//! where the block lays them out. The members are reserved, in their
//! order, but none is declared: whoever checks the block declares each
//! through the rules, with the terms the copy gives. The imports keep
//! their slots, so a mention reads the same member.
//!
//! Time: O(the terms the declarations reach, once for each place their
//! sites start at), each node copied once with a stack of its own.
//! Space: the copy, and one entry of a map for each term copied.

use luminus_structures::{Id, Map};

use crate::block::Block;
use crate::builder::TermBuilder;
use crate::form::{Declaration, Member, Stated, Term, Written};
use crate::share::{children, record_length};
use crate::store::{Node, Tag};

/// A member of a frozen block, its terms written in the builder of the
/// copy: what the block declares of it, the constructors of a former,
/// where it was written and what the block states of it.
#[derive(Clone, Debug)]
pub struct CopiedMember {
    pub member: Member,
    pub declaration: Declaration,
    pub constructors: Vec<Member>,
    pub written: Written,
    pub stated: Stated,
}

impl<'s> TermBuilder<'s> {
    /// A builder that holds the terms of a frozen block, and each member
    /// of the block with its terms in it, none reserved.
    #[must_use]
    pub fn of_frozen(block: &'s Block) -> (Self, Vec<CopiedMember>) {
        let mut builder = Self::new();
        let store = &block.store;
        let (text, ends) = store.names.written();
        let mut start = 0;
        for &end in ends {
            builder
                .store
                .names
                .name(&text[start as usize..end as usize]);
            start = end;
        }
        for (imported, member) in &store.imports {
            builder.import(imported, *member);
        }
        let written = block.written;
        builder.store.sites = written;
        for &(site, parent, inner) in block.written_paths() {
            builder.store.paths.push((site, parent, inner));
            builder.paths_insert((parent, inner), site);
        }
        builder.store.mentioned = store
            .mentioned
            .iter()
            .take(written as usize)
            .copied()
            .collect();
        let mut copier = Copier {
            block,
            done: Map::default(),
        };
        let mut members = Vec::new();
        for (index, entry) in store.members.iter().enumerate() {
            let entry = entry
                .as_ref()
                .expect("a frozen block declares every member");
            let mut term = |term: Term| copier.copy(&mut builder, term);
            let declaration = match entry.declaration {
                Declaration::Declared { type_ } => Declaration::Declared { type_: term(type_) },
                Declaration::Definition { type_, body } => Declaration::Definition {
                    type_: term(type_),
                    body: term(body),
                },
                Declaration::External {
                    type_,
                    mark,
                    variadic,
                    polarities,
                    depth,
                    on_values,
                } => Declaration::External {
                    type_: term(type_),
                    mark,
                    variadic,
                    polarities,
                    depth,
                    on_values,
                },
                Declaration::StaticCell { type_, call } => Declaration::StaticCell {
                    type_: term(type_),
                    call: term(call),
                },
                Declaration::Former {
                    type_,
                    parameters,
                    tag,
                } => Declaration::Former {
                    type_: term(type_),
                    parameters,
                    tag,
                },
                Declaration::Constructor {
                    type_,
                    former,
                    number,
                    name,
                } => Declaration::Constructor {
                    type_: term(type_),
                    former,
                    number,
                    name,
                },
            };
            members.push(CopiedMember {
                member: Member(
                    u32::try_from(index).expect("a block holds fewer than 2^32 members"),
                ),
                declaration,
                constructors: entry.constructors.clone(),
                written: entry.written,
                stated: entry.stated.clone(),
            });
        }
        (builder, members)
    }
}

/// What the copy of a block has written so far: the node of the builder
/// of each term of the block, by its node and where its sites start.
struct Copier<'b> {
    block: &'b Block,
    done: Map<(u32, u32), Id<Node>>,
}

/// A node of the block whose children are being copied.
struct Open {
    node: Id<Node>,
    base: u32,
    children: Vec<(crate::share::Child, Id<Node>, u32)>,
    next: usize,
}

impl Copier<'_> {
    /// The term of the builder a term of the block is.
    fn copy(&mut self, builder: &mut TermBuilder<'_>, term: Term) -> Term {
        Term(self.node(builder, term.0, term.1), 0)
    }

    fn node(&mut self, builder: &mut TermBuilder<'_>, root: Id<Node>, base: u32) -> Id<Node> {
        if let Some(&done) = self.done.get(&(root.word(), base)) {
            return done;
        }
        let mut stack = vec![self.open(root, base)];
        loop {
            let top = stack.last_mut().expect("the root is open");
            if let Some(&(_, child, child_base)) = top.children.get(top.next) {
                if self.done.contains_key(&(child.word(), child_base)) {
                    top.next += 1;
                } else {
                    let open = self.open(child, child_base);
                    stack.push(open);
                }
                continue;
            }
            let open = stack.pop().expect("the root is open");
            let made = self.close(builder, &open);
            self.done.insert((open.node.word(), open.base), made);
            match stack.last_mut() {
                Some(parent) => parent.next += 1,
                None => return made,
            }
        }
    }

    fn open(&self, node: Id<Node>, base: u32) -> Open {
        let store = &self.block.store;
        let read = store.nodes[node];
        let offsets = store.offsets_of(node, base);
        let children = match read.tag() {
            Tag::Variable | Tag::Mention | Tag::Sort | Tag::Unknown => Vec::new(),
            _ => {
                let extra = store.words(read);
                children(read, extra)
                    .0
                    .into_iter()
                    .map(|child| {
                        let word = extra[child.at as usize];
                        let word = if child.packed {
                            crate::store::default_word(word) - 1
                        } else {
                            word
                        };
                        let id = Id::from_word(word).expect("a child is a node");
                        (child, id, offsets.of(child.ordinal as usize))
                    })
                    .collect()
            }
        };
        Open {
            node,
            base,
            children,
            next: 0,
        }
    }

    fn close(&self, builder: &mut TermBuilder<'_>, open: &Open) -> Id<Node> {
        let store = &self.block.store;
        let read = store.nodes[open.node];
        match read.tag() {
            Tag::Mention | Tag::Sort => {
                let site = if read.payload != 0 {
                    store.site_words[open.base as usize]
                } else {
                    0
                };
                builder.small_node(Node {
                    head: read.head,
                    payload: site,
                })
            }
            Tag::Variable | Tag::Unknown => builder.small_node(read),
            tag => {
                let extra = store.words(read);
                let length = record_length(read, extra);
                let mut words = extra[..length].to_vec();
                for &(child, id, child_base) in &open.children {
                    let made = self.done[&(id.word(), child_base)];
                    let word = &mut words[child.at as usize];
                    *word = if child.packed {
                        crate::store::with_default_word(*word, made.word() + 1)
                            .expect("a copy holds no more terms than a block")
                    } else {
                        made.word()
                    };
                }
                builder.large_node(tag, read.field(), &words)
            }
        }
    }
}
