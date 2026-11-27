//! Each structure of a frozen block once, with its sites beside it.
//!
//! A builder writes a site in the node of its mention or of its sort, so
//! two terms that differ only by their sites are two terms, and so is
//! every term above them: a body that writes one mention many times
//! holds a node for each. A frozen block holds the structure once. Its
//! sites are one vector of the block, and a term is a structure and where
//! its sites start in the vector: a mention that has a site and a sort
//! read theirs at the start.
//!
//! A node that has a site below it holds, for each child, where the
//! sites of the child start: an offset from the start of the node, or an
//! absolute start. The sites of a term are laid out the first time the
//! term is reached from the declarations, children in order, so a child
//! reached there starts at an offset that depends on the structure alone,
//! and two terms of one shape have one node whatever their sites. A term
//! the builder held once and that is reached again has its sites laid
//! out already: the slot that reaches it holds their absolute start, so
//! the vector holds each site of the builder's terms once and never the
//! size of a term written out as a tree. A child with no site below it
//! starts at zero, so a term with no site is one value wherever it
//! stands. This is the offset rowan keeps in the slot of a parent
//! (`GreenChild::Node { rel_offset, .. }`) with the count of
//! swift-syntax (`RawSyntax`, `totalNodes`) left out, since a slot says
//! where and nothing reads how many.
//!
//! The children of a form are numbered for their offsets:
//!
//! | Form | Children, in the order of their offsets |
//! |---|---|
//! | application | the function, then the arguments |
//! | function, function type, tuple type | the body or result, then the type and the default of each binder |
//! | branch | the body, then the type of each hypothesis |
//! | `match` | the scrutinee, the motive, the default branch, the branch of the proof, then the branches |
//! | sequence | the result, then one for each word of the statements |
//! | tuple | the fields |
//! | projection | the value |
//! | cast, ap | their four parts |
//!
//! Time and space: O(the nodes and the words of the block), each node of
//! the copy visited once. Reading a child is O(1), a branch by its
//! number, a binder by its position and a statement by its cursor
//! included.

use luminus_structures::{Id, Table};

use crate::form::{ABSOLUTE, Declaration, Term};
use crate::store::{Node, StatementKind, Store, Tag};
use luminus_structures::Map;

/// A child of a node: where its word is in the record of the node, the
/// number of its offset, and whether the word packs it above a mark.
#[derive(Clone, Copy)]
pub(crate) struct Child {
    pub(crate) at: u32,
    pub(crate) ordinal: u32,
    pub(crate) packed: bool,
}

/// What a node of the copy came to.
#[derive(Clone, Copy)]
struct Shared {
    node: Id<Node>,
    /// Where its sites were laid out.
    start: u32,
    /// Whether it has a site below it.
    sited: bool,
}

/// A node whose children are being shared.
struct Open {
    from: Id<Node>,
    start: u32,
    children: Vec<Child>,
    next: usize,
    offsets: Vec<u32>,
    record: u32,
    sited: bool,
}

struct Sharer {
    from: Store,
    to: Store,
    nodes: Table<Node>,
    done: Vec<Option<Shared>>,
    known: Map<Vec<u32>, Id<Node>>,
}

/// The store of a frozen block from the copy `freeze` made, in which a
/// site is still in its node, and the term each of `kept` is there, laid
/// out after the members and the rules.
pub(crate) fn share(mut from: Store, kept: &[Term]) -> (Store, Vec<Term>) {
    let mut to = Store::new();
    to.shared = true;
    to.imports = std::mem::take(&mut from.imports);
    to.names = std::mem::take(&mut from.names);
    to.sites = from.sites;
    to.paths = std::mem::take(&mut from.paths);
    to.mentioned = std::mem::take(&mut from.mentioned);
    let members = std::mem::take(&mut from.members);
    let rules = std::mem::take(&mut from.rules);
    let mut sharer = Sharer {
        done: vec![None; from.nodes.len()],
        from,
        to,
        nodes: Table::new(),
        known: Map::default(),
    };
    for entry in members {
        let mut entry = entry.expect("freezing declared every member");
        entry.declaration = match entry.declaration {
            Declaration::Declared { type_ } => Declaration::Declared {
                type_: sharer.term(type_),
            },
            Declaration::Definition { type_, body } => Declaration::Definition {
                type_: sharer.term(type_),
                body: sharer.term(body),
            },
            Declaration::External {
                type_,
                mark,
                variadic,
                polarities,
                depth,
            } => Declaration::External {
                type_: sharer.term(type_),
                mark,
                variadic,
                polarities,
                depth,
            },
            Declaration::Former {
                type_,
                parameters,
                tag,
            } => Declaration::Former {
                type_: sharer.term(type_),
                parameters,
                tag,
            },
            Declaration::Constructor {
                type_,
                former,
                number,
            } => Declaration::Constructor {
                type_: sharer.term(type_),
                former,
                number,
            },
        };
        sharer.to.members.push(Some(entry));
    }
    for rule in rules {
        let rule = sharer.term(rule);
        sharer.to.rules.push(rule);
    }
    let kept = kept.iter().map(|&term| sharer.term(term)).collect();
    sharer.to.nodes = sharer.nodes;
    (sharer.to, kept)
}

impl Sharer {
    /// The term of the block that a term of the copy is.
    fn term(&mut self, term: Term) -> Term {
        let shared = self.share(term.0);
        Term(shared.node, if shared.sited { shared.start } else { 0 })
    }

    /// Shares a node and all it reaches; the stack stands for the
    /// recursion, so a deep term costs no depth.
    fn share(&mut self, root: Id<Node>) -> Shared {
        if let Some(shared) = self.done[root.index()] {
            return shared;
        }
        let mut stack = vec![self.open(root)];
        loop {
            let top = stack.last_mut().expect("the root is open");
            if let Some(&child) = top.children.get(top.next) {
                let id = self.child(top.record, child);
                match self.done[id.index()] {
                    Some(shared) => {
                        // A term reached before: its sites are where
                        // they were laid out.
                        top.offsets[child.ordinal as usize] =
                            ABSOLUTE | if shared.sited { shared.start } else { 0 };
                        top.sited |= shared.sited;
                        top.next += 1;
                    }
                    None => {
                        let open = self.open(id);
                        stack.push(open);
                    }
                }
                continue;
            }
            let open = stack.pop().expect("the root is open");
            let shared = self.close(&open);
            self.done[open.from.index()] = Some(shared);
            let Some(parent) = stack.last_mut() else {
                return shared;
            };
            let child = parent.children[parent.next];
            parent.offsets[child.ordinal as usize] = if shared.sited {
                shared.start - parent.start
            } else {
                ABSOLUTE
            };
            parent.sited |= shared.sited;
            parent.next += 1;
        }
    }

    /// The node of the copy a child word of a record names.
    fn child(&self, record: u32, child: Child) -> Id<Node> {
        let word = self.from.extra[(record + child.at) as usize];
        let word = if child.packed {
            crate::store::default_word(word) - 1
        } else {
            word
        };
        Id::from_word(word).expect("a child is a node")
    }

    fn open(&mut self, from: Id<Node>) -> Open {
        let node = self.from.nodes[from];
        let start = self.to.site_words.len() as u32;
        let mut sited = false;
        let (children, ordinals) = match node.tag() {
            Tag::Mention | Tag::Sort => {
                if node.payload != 0 {
                    self.to.site_words.push(node.payload);
                    sited = true;
                }
                (Vec::new(), 0)
            }
            _ => self.children(node),
        };
        Open {
            from,
            start,
            children,
            next: 0,
            offsets: vec![ABSOLUTE; ordinals as usize],
            record: node.payload,
            sited,
        }
    }

    /// The children of a node of the copy, in the order their sites are
    /// laid out, and how many offsets its form has.
    fn children(&self, node: Node) -> (Vec<Child>, u32) {
        children(node, self.from.words(node))
    }

    /// How many words the record of a node of the copy has.
    fn record_length(&self, node: Node) -> usize {
        record_length(node, self.from.words(node))
    }

    /// The node of the block for a node of the copy whose children are
    /// shared: the one that has its words and its offsets, made where
    /// there is none.
    fn close(&mut self, open: &Open) -> Shared {
        let node = self.from.nodes[open.from];
        let length = self.record_length(node);
        let mut key = vec![node.head];
        match node.tag() {
            Tag::Mention | Tag::Sort => key.push(u32::from(node.payload != 0)),
            _ if length == 0 => key.push(node.payload),
            _ => {
                let start = node.payload as usize;
                key.extend_from_slice(&self.from.extra[start..start + length]);
                for &child in &open.children {
                    let shared = self.done[self.child(open.record, child).index()]
                        .expect("children are shared before parents");
                    let word = &mut key[1 + child.at as usize];
                    *word = if child.packed {
                        crate::store::with_default_word(*word, shared.node.word() + 1)
                            .expect("a shared block holds no more terms than the copy")
                    } else {
                        shared.node.word()
                    };
                }
                if open.sited {
                    key.extend_from_slice(&open.offsets);
                }
            }
        }
        let shared = |node| Shared {
            node,
            start: open.start,
            sited: open.sited,
        };
        if let Some(&known) = self.known.get(&key) {
            return shared(known);
        }
        let made = if length == 0 {
            Node {
                head: node.head,
                payload: key[1],
            }
        } else {
            let start = self.to.extra.len() as u32;
            self.to.extra.extend_from_slice(&key[1..=length]);
            Node {
                head: node.head,
                payload: start,
            }
        };
        let id = self.nodes.push(made);
        self.to.offset_starts.push(if length != 0 && open.sited {
            self.to.offsets.extend_from_slice(&open.offsets);
            (self.to.offsets.len() - open.offsets.len()) as u32 + 1
        } else {
            0
        });
        self.known.insert(key, id);
        shared(id)
    }
}

/// The children of a node, in the order their sites are laid out, and
/// how many offsets its form has: `extra` is the words of the store from
/// where its record starts. A node of a builder and of a shared store
/// keep their children at the same words.
pub(crate) fn children(node: Node, extra: &[u32]) -> (Vec<Child>, u32) {
    let mut children = Vec::new();
    let mut child = |at: usize, ordinal: usize, packed: bool| {
        let present = if packed {
            crate::store::default_word(extra[at]) > 1
        } else {
            extra[at] != 0
        };
        if present {
            children.push(Child {
                at: at as u32,
                ordinal: ordinal as u32,
                packed,
            });
        }
    };
    let ordinals = match node.tag() {
        Tag::Application => {
            let count = extra[1] as usize;
            child(0, 0, false);
            for argument in 0..count {
                child(2 + argument, 1 + argument, false);
            }
            1 + count
        }
        Tag::FunctionType | Tag::Function | Tag::TupleType => {
            let count = crate::store::head_count(extra[0]) as usize;
            for binder in 0..count {
                child(2 + 3 * binder, 1 + 2 * binder, false);
                child(4 + 3 * binder, 2 + 2 * binder, true);
            }
            child(1, 0, false);
            1 + 2 * count
        }
        Tag::Branch => {
            let (names, hypotheses) = (extra[0] as usize, extra[1] as usize);
            for hypothesis in 0..hypotheses {
                child(3 + names + hypothesis, 1 + hypothesis, false);
            }
            child(2, 0, false);
            1 + hypotheses
        }
        Tag::Match => {
            let count = extra[4] as usize;
            for part in 0..4 {
                child(part, part, false);
            }
            for branch in 0..count {
                child(6 + 2 * branch, 4 + branch, false);
            }
            4 + count
        }
        Tag::Sequence => {
            // A word of the statements at `at` has the offset
            // `at - 3`: the result has the first.
            let mut at = 4;
            for _ in 0..extra[2] {
                let names = crate::store::head_count(extra[at]) as usize;
                match crate::store::statement_kind(extra[at]) {
                    StatementKind::Bind => {
                        child(at + 1, at - 2, false);
                        child(at + 4, at + 1, false);
                        at += 5;
                    }
                    StatementKind::Open => {
                        child(at + 1, at - 2, false);
                        at += 2 + names;
                    }
                    StatementKind::Join => {
                        child(at + 1, at - 2, false);
                        child(at + 4, at + 1, false);
                        at += 5 + names;
                    }
                    StatementKind::Take => {
                        child(at + 1, at - 2, false);
                        child(at + 3, at, false);
                        child(at + 5, at + 2, false);
                        let hypotheses = extra[at + 4] as usize;
                        let others = 2 * extra[at + 6] as usize;
                        for pair in (0..others).step_by(2) {
                            child(at + 8 + pair, at + 5 + pair, false);
                        }
                        let types = at + 7 + others + names;
                        for hypothesis in 0..hypotheses {
                            child(types + hypothesis, types + hypothesis - 3, false);
                        }
                        at = types + hypotheses;
                    }
                }
            }
            child(1, 0, false);
            1 + extra[3] as usize
        }
        Tag::Tuple => {
            let count = extra[0] as usize;
            for field in 0..count {
                child(1 + field, field, false);
            }
            count
        }
        Tag::Projection | Tag::Number => {
            child(0, 0, false);
            1
        }
        Tag::Offset | Tag::Field | Tag::Cut => {
            child(0, 0, false);
            child(1, 1, false);
            2
        }
        Tag::List => {
            let count = extra[1] as usize;
            child(0, 0, false);
            for item in 0..count {
                child(2 + item, 1 + item, false);
            }
            1 + count
        }
        Tag::Mend => {
            let count = extra[2] as usize;
            child(0, 0, false);
            child(1, 1, false);
            for piece in 0..count {
                child(3 + piece, 2 + piece, false);
            }
            2 + count
        }
        Tag::Array => {
            let count = (extra[2] >> 1) as usize;
            child(0, 0, false);
            child(1, 1, false);
            for item in 0..count {
                child(3 + item, 2 + item, false);
            }
            2 + count
        }
        Tag::Cast | Tag::Ap | Tag::Sized => {
            for part in 0..4 {
                child(part, part, false);
            }
            4
        }
        Tag::Decided => {
            child(0, 0, false);
            1
        }
        // A leaf has no child, and a frozen block holds no unknown.
        Tag::Variable | Tag::Mention | Tag::Sort | Tag::Unknown => 0,
    };
    (children, ordinals as u32)
}

/// How many words the record of a node has, `extra` read as `children`
/// reads it.
pub(crate) fn record_length(node: Node, extra: &[u32]) -> usize {
    match node.tag() {
        Tag::Application => 2 + extra[1] as usize,
        Tag::FunctionType | Tag::Function | Tag::TupleType => {
            2 + 3 * crate::store::head_count(extra[0]) as usize
        }
        Tag::Branch => 3 + (extra[0] + extra[1]) as usize,
        Tag::Match => 5 + 2 * extra[4] as usize,
        Tag::Sequence => 4 + extra[3] as usize,
        Tag::Tuple => 1 + extra[0] as usize,
        Tag::Projection => 2,
        Tag::Field => 3,
        Tag::Cut => 2,
        Tag::Mend => 3 + extra[2] as usize,
        Tag::Number | Tag::Offset => 3 + extra[2] as usize,
        Tag::List => 2 + extra[1] as usize,
        Tag::Array => 3 + (extra[2] >> 1) as usize,
        Tag::Cast | Tag::Ap | Tag::Sized => 4,
        Tag::Decided => 3 + extra[2] as usize,
        // A leaf is its head and its payload.
        Tag::Variable | Tag::Mention | Tag::Sort | Tag::Unknown => 0,
    }
}

/// Where the record of a node holds a name, a binder's or one a branch
/// or a statement binds, `extra` read as `children` reads it: the one
/// list of the names of a form, for whoever reads a term by its text.
pub(crate) fn name_words(node: Node, extra: &[u32]) -> Vec<usize> {
    match node.tag() {
        Tag::FunctionType | Tag::Function | Tag::TupleType => {
            let count = crate::store::head_count(extra[0]) as usize;
            (0..count).map(|binder| 3 + 3 * binder).collect()
        }
        Tag::Branch => (3..3 + extra[0] as usize).collect(),
        Tag::Sequence => {
            let mut names = Vec::new();
            let mut at = 4;
            for _ in 0..extra[2] {
                let count = crate::store::head_count(extra[at]) as usize;
                match crate::store::statement_kind(extra[at]) {
                    StatementKind::Bind => {
                        names.push(at + 2);
                        at += 5;
                    }
                    StatementKind::Open => {
                        names.extend(at + 2..at + 2 + count);
                        at += 2 + count;
                    }
                    StatementKind::Join => {
                        names.push(at + 2);
                        if extra[at + 3] == crate::store::LABEL {
                            names.extend(at + 5..at + 5 + count);
                        }
                        at += 5 + count;
                    }
                    StatementKind::Take => {
                        let hypotheses = extra[at + 4] as usize;
                        let others = 2 * extra[at + 6] as usize;
                        let first = at + 7 + others;
                        names.extend(first..first + count);
                        at = first + count + hypotheses;
                    }
                }
            }
            names
        }
        Tag::Variable
        | Tag::Mention
        | Tag::Sort
        | Tag::Unknown
        | Tag::Application
        | Tag::Match
        | Tag::Tuple
        | Tag::Projection
        | Tag::Cast
        | Tag::Ap
        | Tag::Number
        | Tag::List
        | Tag::Offset
        | Tag::Decided
        | Tag::Array
        | Tag::Sized
        | Tag::Field
        | Tag::Cut
        | Tag::Mend => Vec::new(),
    }
}
