//! The copies of a build as flat tables with indices: the copies, the
//! nodes of their bodies, one pool of the lists the nodes hold, the
//! declared functions they call and the constants they hold.
//!
//! **A copy** is a definition that runs at the values of its instance
//! binders (`language/values.md`, Keys). Its body holds only what runs:
//! what the rules erase at the copy is absent, or `Node::Erased` where a
//! place must be kept, as an argument for a binder that does not run.
//! A copy is declared first and its body written later, so a call may
//! name a copy whose body is not written yet, as a cycle of calls needs.
//!
//! **A node** names the nodes it holds by their ids, and a list of nodes
//! is a run of the pool. So a body of a hundred thousand statements is a
//! list of a hundred thousand ids, and a reader walks it with a loop.
//!
//! Time: O(1) to add or read an entry, O(its length) to add a list.
//! Space: one entry for each copy, node, declared function and constant,
//! one id for each item of a list, and the bytes of each constant.

use crate::Prototype;
use luminus_structures::{Id, Table};
use luminus_terms::{Block, Member};
use std::sync::Arc;

/// The member a copy or a declared function is, in its block: none for
/// the block whose end walked it.
#[derive(Clone, Debug)]
pub struct Owner {
    pub block: Option<Arc<Block>>,
    pub member: Member,
}

/// A place in the frame of a copy: a binder of the copy in the program, or
/// a name a sequence binds in the program, by its number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Slot(pub u32);

/// A run of the pool of lists.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct List {
    first: u32,
    count: u32,
}

impl List {
    /// How many nodes it holds.
    #[must_use]
    pub fn count(self) -> u32 {
        self.count
    }
}

/// What a call calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    Copy(Id<Copy>),
    Declared(Id<Declared>),
}

/// A part of a body that runs, or the place of one that is erased.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Node {
    /// A part the rules erase, where a place is kept for it.
    Erased,
    /// The value in a slot of the frame.
    Local(Slot),
    /// A value the checker computed, as its bytes.
    Constant(Id<Constant>),
    /// The address of a constant held once in read-only static data: a
    /// string literal is its bytes and a zero byte
    /// (`language/values.md`, Strings).
    Address(Id<Constant>),
    /// A call, given one node for each binder of the callee, in order.
    Call { callee: Callee, arguments: List },
    /// Statements run in order, then the value of the sequence.
    Sequence { statements: List, result: Id<Node> },
    /// A value that runs bound to a name: to its slot where the name is in
    /// the program, to none where it is held `ghost` or `tracked`.
    Bind { slot: Option<Slot>, value: Id<Node> },
}

/// A copy: its member, how many slots its frame has, of which the first
/// are its binders in the program, and its body once written.
#[derive(Clone, Debug)]
pub struct Copy {
    owner: Owner,
    parameters: u32,
    slots: u32,
    body: Option<Id<Node>>,
}

impl Copy {
    #[must_use]
    pub fn owner(&self) -> &Owner {
        &self.owner
    }

    /// How many binders of the copy are in the program: the slots from 0.
    #[must_use]
    pub fn parameters(&self) -> u32 {
        self.parameters
    }

    /// How many slots its frame has.
    #[must_use]
    pub fn slots(&self) -> u32 {
        self.slots
    }

    /// Its body, none until it is written.
    #[must_use]
    pub fn body(&self) -> Option<Id<Node>> {
        self.body
    }
}

/// A declared function a copy calls, and how it crosses to C: none where
/// the layout of a part stays stuck.
#[derive(Clone, Debug)]
pub struct Declared {
    pub owner: Owner,
    pub prototype: Option<Prototype>,
}

/// A value the checker computed, as the bytes of its layout.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Constant {
    pub bytes: Vec<u8>,
}

/// The erased copies of a build.
#[derive(Default)]
pub struct Copies {
    copies: Table<Copy>,
    nodes: Table<Node>,
    lists: Vec<Id<Node>>,
    declared: Table<Declared>,
    constants: Table<Constant>,
}

impl Copies {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// A copy whose body is not written yet.
    pub fn declare_copy(&mut self, owner: Owner, parameters: u32, slots: u32) -> Id<Copy> {
        self.copies.push(Copy {
            owner,
            parameters,
            slots,
            body: None,
        })
    }

    /// Writes the body of a copy declared.
    ///
    /// # Panics
    ///
    /// Where its body is written already.
    pub fn write_body(&mut self, copy: Id<Copy>, body: Id<Node>) {
        let copy = &mut self.copies[copy];
        assert!(copy.body.is_none(), "the body of a copy is written once");
        copy.body = Some(body);
    }

    pub fn node(&mut self, node: Node) -> Id<Node> {
        self.nodes.push(node)
    }

    /// A list of the nodes, in order.
    ///
    /// # Panics
    ///
    /// Where the pool would hold more than 2^32 ids.
    pub fn list(&mut self, nodes: &[Id<Node>]) -> List {
        let first = u32::try_from(self.lists.len()).expect("the pool of lists is full");
        let count = u32::try_from(nodes.len()).expect("a list holds fewer than 2^32 nodes");
        self.lists.extend_from_slice(nodes);
        List { first, count }
    }

    pub fn declared_function(&mut self, declared: Declared) -> Id<Declared> {
        self.declared.push(declared)
    }

    pub fn constant(&mut self, constant: Constant) -> Id<Constant> {
        self.constants.push(constant)
    }

    #[must_use]
    pub fn copy(&self, copy: Id<Copy>) -> &Copy {
        &self.copies[copy]
    }

    /// Each copy with its id, in the order they were declared.
    pub fn each_copy(&self) -> impl Iterator<Item = (Id<Copy>, &Copy)> {
        (0..self.copies.len()).map(|index| {
            let copy = Id::from_index(index);
            (copy, &self.copies[copy])
        })
    }

    #[must_use]
    pub fn read(&self, node: Id<Node>) -> Node {
        self.nodes[node]
    }

    /// The nodes of a list, in order.
    #[must_use]
    pub fn items(&self, list: List) -> &[Id<Node>] {
        &self.lists[list.first as usize..(list.first + list.count) as usize]
    }

    #[must_use]
    pub fn declared(&self, declared: Id<Declared>) -> &Declared {
        &self.declared[declared]
    }

    #[must_use]
    pub fn constant_of(&self, constant: Id<Constant>) -> &Constant {
        &self.constants[constant]
    }
}
