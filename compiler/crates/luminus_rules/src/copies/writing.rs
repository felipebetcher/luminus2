//! What the walk of a build writes (`copies.rs`): the erased copies, as
//! `luminus_copies` holds them, in the same loop that walks them.
//!
//! **Each part carries the node it fills.** A part is pushed with a node
//! reserved for it, and the walk writes that node when it reaches the
//! part; a part pushed with none is walked and written nowhere, as the
//! parts of a form not written yet are.
//!
//! **A variable is found by its place**, the frame that holds it and its
//! position there (`State::place_of`), which the walk gives where it
//! binds it: a slot of the copy's frame where it is in the program,
//! erased where it is not, and known where the checker computed its
//! value, as a key or a `constant`, which is written where it is read.
//!
//! **A sequence is finished last.** Its statements are known where it is
//! met, but whether a value bound to no slot is erased whole, as a call
//! of a tracked function given nothing that runs, is known only once its
//! parts are walked. So a sequence waits until the stack of parts is back
//! to the length it had when the sequence was met, which is when every
//! part it pushed and every part they pushed are walked; then each
//! statement that binds nothing and runs nothing is dropped, and a
//! sequence of no statement is its result. A part held `ghost` or
//! `tracked` where it stands, which is not in the program, is written so:
//! what runs in its parts, then nothing, which is erased whole where
//! nothing runs, as a call of a tracked function or a tuple of tokens.
//!
//! Time: O(1) to place a variable or to find it, and O(the declared
//! functions) to find one. Space: the copies written, and
//! for the copy in work the places of its frames and the sequences
//! waiting.

use crate::value::{Frame, Global};
use luminus_copies::{Callee, Copies, Declared, Node, Owner, Prototype, Slot};
use luminus_rules_use_count::replay::compiled::Copy;
use luminus_structures::{Id, Map};

/// The copies waiting to be walked, each with its id where a build
/// writes it.
pub(super) type Work = Vec<(Copy, Option<Id<luminus_copies::Copy>>)>;

/// Where a binder or a name of the copy in work is.
#[derive(Clone, Copy)]
pub(super) enum Placed {
    /// In a slot of the frame.
    Slot(Slot),
    /// Not in the program at the copy.
    Erased,
    /// A value the checker computed, written where it is read.
    Known,
}

/// A statement of a sequence waiting to be finished.
#[derive(Clone, Copy)]
pub(super) enum Written {
    /// A value that runs, bound to a slot or to none.
    Bind(Option<Slot>, Id<Node>),
    /// A statement the walk does not write yet.
    Unwritten,
}

/// A sequence waiting until the stack of parts is back to `length`.
struct Unfinished {
    length: usize,
    node: Id<Node>,
    statements: Vec<Written>,
    result: Id<Node>,
}

/// The copies a build writes, and what the walk of one copy keeps.
#[derive(Default)]
pub(super) struct Writing {
    pub(super) copies: Copies,
    /// Each copy declared, with the copy of the rules it is.
    declared: Vec<(Copy, Id<luminus_copies::Copy>)>,
    /// Each declared function, by its member and its prototype.
    functions: Vec<(Global, Option<Prototype>, Id<Declared>)>,
    /// Of the copy in work: where each binder and name is.
    // tidy(table): no answer: each place the walk of one copy gave, kept until the next copy
    places: Map<(Frame, u32), Placed>,
    /// Of the copy in work: how many slots its frame has so far.
    slots: u32,
    /// Of the copy in work: the sequences waiting, innermost last.
    unfinished: Vec<Unfinished>,
}

impl Writing {
    /// The copies declared so far, each with its id.
    pub(super) fn declared_copies(&self) -> &[(Copy, Id<luminus_copies::Copy>)] {
        &self.declared
    }

    /// A copy declared, its body to be written when the walk reaches it.
    pub(super) fn declare(&mut self, copy: Copy, owner: Owner) -> Id<luminus_copies::Copy> {
        let id = self.copies.declare_copy(Some(owner));
        self.declared.push((copy, id));
        id
    }

    /// The declared function of that member at that prototype, one for
    /// each.
    pub(super) fn function(
        &mut self,
        global: Global,
        owner: Owner,
        prototype: Option<Prototype>,
    ) -> Callee {
        let found = self.functions.iter().find(|(other, other_prototype, _)| {
            other.source() == global.source()
                && other.member() == global.member()
                && *other_prototype == prototype
        });
        if let Some(&(_, _, id)) = found {
            return Callee::Declared(id);
        }
        let id = self.copies.declared_function(Declared {
            owner,
            prototype: prototype.clone(),
        });
        self.functions.push((global, prototype, id));
        Callee::Declared(id)
    }

    /// Starts the walk of a copy: no place and no slot yet.
    pub(super) fn begin_copy(&mut self) {
        self.places = Map::new();
        self.slots = 0;
        self.unfinished.clear();
    }

    /// The next slot of the copy's frame.
    pub(super) fn slot(&mut self) -> Slot {
        let slot = Slot(self.slots);
        self.slots += 1;
        slot
    }

    /// How many slots the copy's frame has so far.
    pub(super) fn slots(&self) -> u32 {
        self.slots
    }

    pub(super) fn place(&mut self, frame: Frame, position: u32, placed: Placed) {
        self.places.insert((frame, position), placed);
    }

    pub(super) fn placed(&self, frame: Frame, position: u32) -> Option<Placed> {
        self.places.get(&(frame, position)).copied()
    }

    /// A sequence met where the stack of parts had `length` parts, to be
    /// finished when it has that many again.
    pub(super) fn wait(
        &mut self,
        length: usize,
        node: Id<Node>,
        statements: Vec<Written>,
        result: Id<Node>,
    ) {
        self.unfinished.push(Unfinished {
            length,
            node,
            statements,
            result,
        });
    }

    /// Writes at `node` a part that is not in the program at the copy,
    /// given the nodes of its parts that are walked: what runs in them,
    /// then nothing. Erased whole where nothing runs.
    pub(super) fn erased_after(&mut self, length: usize, node: Id<Node>, parts: &[Id<Node>]) {
        let statements = parts
            .iter()
            .map(|&part| Written::Bind(None, part))
            .collect();
        let result = self.copies.node(Node::Erased);
        self.wait(length, node, statements, result);
    }

    /// Finishes each sequence waiting for a stack of `length` parts, or
    /// of fewer, innermost first.
    pub(super) fn finish(&mut self, length: usize) {
        while let Some(last) = self.unfinished.last()
            && last.length >= length
        {
            let Some(sequence) = self.unfinished.pop() else {
                return;
            };
            let mut statements = Vec::with_capacity(sequence.statements.len());
            for statement in sequence.statements {
                statements.push(match statement {
                    Written::Bind(None, value) if self.copies.read(value) == Node::Erased => {
                        continue;
                    }
                    Written::Bind(slot, value) => self.copies.node(Node::Bind { slot, value }),
                    Written::Unwritten => self.copies.node(Node::Unwritten),
                });
            }
            let node = match statements.is_empty() {
                true => self.copies.read(sequence.result),
                false => Node::Sequence {
                    statements: self.copies.list(&statements),
                    result: sequence.result,
                },
            };
            self.copies.write(sequence.node, node);
        }
    }
}
