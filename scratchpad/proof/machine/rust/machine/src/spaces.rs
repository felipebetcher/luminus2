//! Spaces and the store (Machine.v "groups" and "the store").
//!
//! A space has its own layer of the store: each fact's join of what was
//! told in it. A read joins the layers from Root in; a tell is judged
//! against what is held and joined into its space's layer.
//!
//! Time, for now as Machine.v: O(the spaces around) to read or tell, and
//! O(every space) to find what is made inside a space.

use std::any::TypeId;

use rules::{Answer, Asked, Cell, Refusal, Rules, ValueId};
use structures::Map;

use crate::names::{Key, Place};
use crate::{Machine, SpaceId, TaskId};

/// A fact as the store holds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Fact {
    /// A fact a block owns, known by its kind, the block's key and its form.
    Owned {
        kind: TypeId,
        block: Key,
        form: ValueId,
    },
    /// A hole's filling.
    Made(Cell),
    /// A cell named by a value no step made: nothing tells it.
    Unmade(ValueId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpaceKind {
    Root,
    /// A block's space: its work, the question asked of it.
    Block(Asked),
    /// A block's try: the attempt its rule opens first.
    Try(Key),
    /// An attempt's space.
    Attempt,
}

/// What a block's try met, in the log no step reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Failure {
    /// A tell the join or the fact refused.
    Conflict(Fact, ValueId),
    /// A requirement whose question answered otherwise.
    Unmet(Asked, ValueId),
    /// The refusal its body answered.
    Refused(Refusal),
    /// What a task of a space refused as stuck waited on, where it waited
    /// on a fact.
    Stuck(Option<Fact>),
}

/// Each fact's value in a space, and the order the facts came in.
pub struct Layer {
    values: Map<Fact, ValueId>,
    order: Vec<Fact>,
}

impl Layer {
    pub fn new() -> Layer {
        Layer {
            values: Map::new(),
            order: Vec::new(),
        }
    }

    pub fn get(&self, fact: Fact) -> Option<ValueId> {
        self.values.get(&fact).copied()
    }

    pub fn set(&mut self, fact: Fact, value: ValueId) {
        if self.values.insert(fact, value).is_none() {
            self.order.push(fact);
        }
    }

    pub fn entries(&self) -> Vec<(Fact, ValueId)> {
        self.order
            .iter()
            .map(|fact| {
                (
                    *fact,
                    self.values
                        .get(fact)
                        .copied()
                        .expect("each fact in order has a value"),
                )
            })
            .collect()
    }
}

pub struct Space {
    /// The place its body starts at: orders choices, and nothing else.
    pub name: Place,
    pub around: Option<SpaceId>,
    pub kind: SpaceKind,
    pub layer: Layer,
    /// The holes made in it.
    pub made: Vec<Cell>,
    /// What its body answered, and where it ended.
    pub answer: Option<Answer>,
    pub ended_at: Place,
    /// The task waiting for it.
    pub waiter: Option<TaskId>,
}

impl Space {
    pub fn new(name: Place, around: Option<SpaceId>, kind: SpaceKind) -> Space {
        Space {
            name,
            around,
            kind,
            layer: Layer::new(),
            made: Vec::new(),
            answer: None,
            ended_at: Place::EMPTY,
            waiter: None,
        }
    }
}

impl<R: Rules> Machine<R> {
    pub(crate) fn space(&self, id: SpaceId) -> &Space {
        self.spaces.get(id).expect("a live space")
    }

    pub(crate) fn space_mut(&mut self, id: SpaceId) -> &mut Space {
        self.spaces.get_mut(id).expect("a live space")
    }

    /// `id` and every space around it, innermost first.
    pub(crate) fn chain(&self, id: SpaceId) -> Vec<SpaceId> {
        let mut chain = vec![id];
        let mut at = id;
        while let Some(around) = self.space(at).around {
            chain.push(around);
            at = around;
        }
        chain
    }

    /// Whether `id` is `around` or inside it.
    pub(crate) fn within(&self, id: SpaceId, around: SpaceId) -> bool {
        self.chain(id).contains(&around)
    }

    pub(crate) fn strictly(&self, id: SpaceId, around: SpaceId) -> bool {
        id != around && self.within(id, around)
    }

    /// A trial and a round are seen through: their work is their frame's.
    pub(crate) fn through(&self, _: SpaceId) -> bool {
        false
    }

    /// A block's space, or Root: outside every attempt of a block.
    pub(crate) fn is_block(&self, id: SpaceId) -> bool {
        matches!(self.space(id).kind, SpaceKind::Block(_) | SpaceKind::Root)
    }

    /// The space a tell is judged by: the nearest that is seen through by
    /// nothing.
    pub(crate) fn frame_of(&self, id: SpaceId) -> SpaceId {
        self.chain(id)
            .into_iter()
            .find(|space| !self.through(*space))
            .unwrap_or(id)
    }

    /// The spaces from `id` out to its frame.
    pub(crate) fn to_frame(&self, id: SpaceId) -> Vec<SpaceId> {
        let mut spaces = Vec::new();
        for space in self.chain(id) {
            spaces.push(space);
            if !self.through(space) {
                break;
            }
        }
        spaces
    }

    /// The attempt `id` is in: a conflict fails it, and it chooses the
    /// choices made in it.
    pub(crate) fn attempt_of(&self, id: SpaceId) -> SpaceId {
        id
    }

    // ------------------------------------------------------------ the store

    pub(crate) fn improve(&self, fact: Fact, old: ValueId, new: ValueId) -> Option<ValueId> {
        match fact {
            Fact::Owned { kind, form, .. } => self.rules.improve(kind, form, old, new),
            Fact::Made(_) | Fact::Unmade(_) => (old == new).then_some(old),
        }
    }

    pub(crate) fn is_final(&self, fact: Fact, value: ValueId) -> bool {
        match fact {
            Fact::Owned { kind, form, .. } => self.rules.is_final(kind, form, value),
            Fact::Made(_) | Fact::Unmade(_) => true,
        }
    }

    /// Whether `held` is at least `value`: the join of the two is `held`.
    pub(crate) fn at_least(&self, fact: Fact, value: ValueId, held: ValueId) -> bool {
        self.improve(fact, value, held) == Some(held)
    }

    /// What the layers of `spaces` hold of `fact`, joined from the
    /// outermost in. A join that refuses keeps the inner value.
    pub(crate) fn held_in(&self, spaces: &[SpaceId], fact: Fact) -> Option<ValueId> {
        spaces.iter().rev().fold(None, |outer, space| {
            match (self.space(*space).layer.get(fact), outer) {
                (Some(inner), Some(outer)) => {
                    Some(self.improve(fact, outer, inner).unwrap_or(inner))
                }
                (Some(inner), None) => Some(inner),
                (None, outer) => outer,
            }
        })
    }

    /// A fact as a task in `id` sees it.
    pub(crate) fn held(&self, id: SpaceId, fact: Fact) -> Option<ValueId> {
        self.held_in(&self.chain(id), fact)
    }

    /// A block's fact is seen by its own block, and by the others once it
    /// has left.
    pub(crate) fn seen(&self, task: TaskId, fact: Fact) -> Option<ValueId> {
        let task = self.task(task);
        match fact {
            Fact::Owned { block, .. } => {
                let mine = self.names.outermost(task.context.open) == Some(block);
                if mine || self.gone(block) {
                    self.held(task.space, fact)
                } else {
                    None
                }
            }
            Fact::Made(_) | Fact::Unmade(_) => self.held(task.space, fact),
        }
    }

    /// Whether the block with this key has left.
    pub(crate) fn gone(&self, block: Key) -> bool {
        self.verdicts
            .iter()
            .any(|(asked, _)| self.block_key_of(*asked) == block)
    }

    /// `value` told of `fact` in `id`: false where it conflicts with what
    /// the spaces it is judged against hold; else `id`'s layer holds the
    /// join of what was told in it.
    pub(crate) fn told_in(&mut self, id: SpaceId, fact: Fact, value: ValueId) -> bool {
        if let Some(held) = self.held_in(&self.chain(id), fact)
            && self.improve(fact, held, value).is_none()
        {
            return false;
        }
        match self.space(id).layer.get(fact) {
            None => {
                self.space_mut(id).layer.set(fact, value);
                self.wake(fact);
                true
            }
            Some(old) => match self.improve(fact, old, value) {
                Some(joined) => {
                    if joined != old {
                        self.space_mut(id).layer.set(fact, joined);
                        self.wake(fact);
                    }
                    true
                }
                None => false,
            },
        }
    }

    /// Made in the frame of `id`: a hole made there, or, in a block's try,
    /// the block's facts.
    pub(crate) fn made_here(&self, id: SpaceId, fact: Fact) -> bool {
        match fact {
            Fact::Owned { block, .. } => {
                matches!(self.space(self.frame_of(id)).kind, SpaceKind::Try(of) if of == block)
            }
            Fact::Made(cell) => self
                .to_frame(id)
                .iter()
                .any(|space| self.space(*space).made.contains(&cell)),
            Fact::Unmade(_) => false,
        }
    }

    /// Made anywhere inside `id`.
    pub(crate) fn made_inside(&self, id: SpaceId, fact: Fact) -> bool {
        match fact {
            Fact::Owned { block, .. } => self.spaces.ids().any(|space| {
                self.within(space, id)
                    && match self.space(space).kind {
                        SpaceKind::Try(of) => of == block,
                        SpaceKind::Block(question) => self.block_key_of(question) == block,
                        _ => false,
                    }
            }),
            Fact::Made(cell) => self
                .spaces
                .ids()
                .any(|space| self.within(space, id) && self.space(space).made.contains(&cell)),
            Fact::Unmade(_) => false,
        }
    }

    /// Made in a space around `id`, up to Root. A block's facts are made
    /// with its space, around every task of the block.
    pub(crate) fn made_around(&self, id: SpaceId, fact: Fact) -> bool {
        match fact {
            Fact::Owned { .. } => true,
            Fact::Made(cell) => self
                .chain(id)
                .iter()
                .any(|space| self.space(*space).made.contains(&cell)),
            Fact::Unmade(_) => false,
        }
    }

    /// A block's fact holds no hole.
    pub(crate) fn holds_no_hole(&self, fact: Fact, value: ValueId) -> bool {
        match fact {
            Fact::Owned { kind, .. } => !self.rules.holds_a_hole(kind, value),
            Fact::Made(_) | Fact::Unmade(_) => true,
        }
    }

    /// A fact no step can tell: a cell that is not a hole.
    pub(crate) fn untold(&self, fact: Fact) -> bool {
        match fact {
            Fact::Made(cell) => !cell.is_hole(),
            Fact::Unmade(_) => true,
            Fact::Owned { .. } => false,
        }
    }

    pub(crate) fn has_left(&self, fact: Fact) -> bool {
        match fact {
            Fact::Owned { block, .. } => self.gone(block),
            Fact::Made(_) | Fact::Unmade(_) => false,
        }
    }
}
