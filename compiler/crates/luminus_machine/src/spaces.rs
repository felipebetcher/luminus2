//! Spaces and the store (Machine.v "groups" and "the store").
//!
//! A space has its own layer of the store: each fact's join of what was
//! told in it. A read joins the layers from Root in; a tell is judged
//! against what is held and joined into its space's layer.
//!
//! Time, for now as Machine.v: O(the spaces around) to read or tell, and
//! O(every space) to find what is made inside a space.

use luminus_rules::Shareable;
use std::any::TypeId;

use luminus_rules::{Answer, Asked, Cell, Refusal, Rules, ValueId};
use luminus_structures::Map;

use crate::names::{Key, Place};
use crate::{Machine, SpaceId, TaskId};
use luminus_structures::Label;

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

#[derive(Clone, Copy, Debug)]
pub enum SpaceKind {
    Root,
    /// A block's space: its work, the question asked of it.
    Block(Asked),
    /// A block's try: the attempt its rule opens first.
    Try(Key),
    /// An attempt's space.
    Attempt,
    /// A trial: an attempt a task of a later stage makes, which takes what
    /// is in its frame and sets it aside.
    Trial,
    /// A question that assumes something of itself, run in a space of its
    /// own: started again from what it answered, until that moves nothing.
    Round {
        question: Asked,
        key: Key,
        assumed: ValueId,
        start: Start,
    },
}

/// Where a round's rule starts, each time it starts again: the context of
/// its asker, on the round's view, with the questions open around it.
#[derive(Clone, Copy, Debug)]
pub struct Start {
    pub scope: luminus_structures::List<crate::Binding>,
    pub forces: luminus_structures::List<(u32, Option<ValueId>)>,
    pub around: crate::Open,
    pub place: Place,
    pub stage: luminus_rules::Stage,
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
#[derive(Clone)]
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

/// Where a space stands among the others: its entry and its exit in one
/// list kept in order (`luminus_structures::OrderList`). A space inside
/// another has its entry and exit between the other's, so "is inside" is
/// two comparisons. A space that ends leaves its labels in the list, where
/// they change no answer about the spaces that stand: a space put back by
/// a trial's trail comes back with them, where it was.
#[derive(Clone, Copy, Debug)]
pub struct Labels {
    pub enter: Label,
    pub exit: Label,
}

#[derive(Clone)]
pub struct Space {
    /// The place its body starts at: orders choices, and nothing else.
    pub name: Place,
    pub around: Option<SpaceId>,
    pub labels: Labels,
    pub kind: SpaceKind,
    pub layer: Layer,
    /// The holes made in it.
    pub made: Vec<Cell>,
    /// What its body answered, and where it ended.
    pub answer: Option<Answer>,
    pub ended_at: Place,
    /// The task waiting for it.
    pub waiter: Option<TaskId>,
    /// When it was made: a space made later at the same handle is another.
    pub born: u64,
    /// The tasks and the spaces directly inside it, as they were put
    /// there: one that has moved on since is passed over where they are
    /// read.
    pub members: Vec<TaskId>,
    pub children: Vec<SpaceId>,
    /// The requirements of a later stage made in it, least first, until
    /// its attempt chooses them.
    pub choices: std::collections::BinaryHeap<std::cmp::Reverse<crate::task::ChoiceKey>>,
    /// How many tasks inside it are active: they can step, or wait on a
    /// fact something outside its frame can still tell. It is stable where
    /// none is.
    pub active: u32,
}

impl Space {
    pub fn new(name: Place, around: Option<SpaceId>, kind: SpaceKind, labels: Labels) -> Space {
        Space {
            name,
            around,
            labels,
            kind,
            layer: Layer::new(),
            made: Vec::new(),
            answer: None,
            ended_at: Place::EMPTY,
            waiter: None,
            born: 0,
            active: 0,
            members: Vec::new(),
            children: Vec::new(),
            choices: std::collections::BinaryHeap::new(),
        }
    }
}

impl<'w, W: Shareable + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// A space made inside `around`, after what is inside it already: it is
    /// born with the count of spaces made.
    pub(crate) fn add_space(&mut self, name: Place, around: SpaceId, kind: SpaceKind) -> SpaceId {
        let outer = self.space(around).labels;
        let enter = self.order.insert_before(outer.exit);
        let exit = self.order.insert_after(enter);
        self.insert_space(Space::new(name, Some(around), kind, Labels { enter, exit }))
    }

    /// A space made between `around` and everything inside it: a trial,
    /// which what is inside its frame moves into. Its labels hold the
    /// labels of all that is inside, which keep theirs.
    pub(crate) fn add_space_around_inside(
        &mut self,
        name: Place,
        around: SpaceId,
        kind: SpaceKind,
    ) -> SpaceId {
        let outer = self.space(around).labels;
        let enter = self.order.insert_after(outer.enter);
        let exit = self.order.insert_before(outer.exit);
        self.insert_space(Space::new(name, Some(around), kind, Labels { enter, exit }))
    }

    fn insert_space(&mut self, mut space: Space) -> SpaceId {
        self.born += 1;
        space.born = self.born;
        let around = space.around;
        let id = self.spaces.insert(space);
        self.stable_spaces.push(id);
        if let Some(around) = around {
            self.space_mut(around).children.push(id);
        }
        id
    }

    /// The space now stands in `around`.
    pub(crate) fn move_space(&mut self, id: SpaceId, around: SpaceId) {
        self.space_mut(id).around = Some(around);
        self.space_mut(around).children.push(id);
    }

    /// The task now stands where its `space` says: it is listed there.
    pub(crate) fn enlist(&mut self, id: TaskId) {
        let space = self.task(id).space;
        self.space_mut(space).members.push(id);
    }

    /// The spaces directly inside `id`.
    pub(crate) fn children_of(&self, id: SpaceId) -> Vec<SpaceId> {
        let mut seen = luminus_structures::Set::new();
        self.space(id)
            .children
            .iter()
            .copied()
            .filter(|child| {
                self.spaces
                    .get(*child)
                    .is_some_and(|inner| inner.around == Some(id))
                    && seen.insert(*child)
            })
            .collect()
    }

    /// The tasks directly inside `id`.
    pub(crate) fn members_of(&self, id: SpaceId) -> Vec<TaskId> {
        let mut seen = luminus_structures::Set::new();
        self.space(id)
            .members
            .iter()
            .copied()
            .filter(|task| {
                self.tasks
                    .get(*task)
                    .is_some_and(|inside| inside.space == id)
                    && seen.insert(*task)
            })
            .collect()
    }

    /// `id` and every space inside it, `id` first.
    pub(crate) fn subtree(&self, id: SpaceId) -> Vec<SpaceId> {
        let mut spaces = vec![id];
        let mut at = 0;
        while at < spaces.len() {
            let children = self.children_of(spaces[at]);
            spaces.extend(children);
            at += 1;
        }
        spaces
    }

    /// Every task inside `id`.
    pub(crate) fn tasks_within(&self, id: SpaceId) -> Vec<TaskId> {
        self.subtree(id)
            .into_iter()
            .flat_map(|space| self.members_of(space))
            .collect()
    }

    pub(crate) fn space(&self, id: SpaceId) -> &Space {
        self.spaces.get(id).expect("a live space")
    }

    pub(crate) fn space_mut(&mut self, id: SpaceId) -> &mut Space {
        self.touch_space(id);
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

    /// Whether `id` is `around` or inside it: two comparisons of labels.
    pub(crate) fn within(&self, id: SpaceId, around: SpaceId) -> bool {
        if id == around {
            return true;
        }
        let (inner, outer) = (self.space(id).labels, self.space(around).labels);
        self.order.precedes(outer.enter, inner.enter) && self.order.precedes(inner.exit, outer.exit)
    }

    /// `within`, by the walk of the spaces around: what the audit checks
    /// the labels against.
    pub(crate) fn within_by_walk(&self, id: SpaceId, around: SpaceId) -> bool {
        let mut at = id;
        loop {
            if at == around {
                return true;
            }
            match self.space(at).around {
                Some(outer) => at = outer,
                None => return false,
            }
        }
    }

    pub(crate) fn strictly(&self, id: SpaceId, around: SpaceId) -> bool {
        id != around && self.within(id, around)
    }

    /// A trial and a round are seen through: their work is their frame's.
    pub(crate) fn through(&self, id: SpaceId) -> bool {
        matches!(
            self.space(id).kind,
            SpaceKind::Trial | SpaceKind::Round { .. }
        )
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

    /// The attempt `id` is in: the nearest space around it that is not a
    /// round. A conflict fails it, and it chooses the choices made in it.
    pub(crate) fn attempt_of(&self, id: SpaceId) -> SpaceId {
        self.chain(id)
            .into_iter()
            .find(|space| !matches!(self.space(*space).kind, SpaceKind::Round { .. }))
            .unwrap_or(id)
    }

    /// The innermost round at or around `id`.
    pub(crate) fn round_around(&self, id: SpaceId) -> Option<SpaceId> {
        self.chain(id)
            .into_iter()
            .find(|space| matches!(self.space(*space).kind, SpaceKind::Round { .. }))
    }

    /// The spaces a tell in `id` is judged against: from `id` out to the
    /// innermost round, or to Root where there is none.
    pub(crate) fn upto_round(&self, id: SpaceId) -> Vec<SpaceId> {
        let mut spaces = Vec::new();
        for space in self.chain(id) {
            spaces.push(space);
            if matches!(self.space(space).kind, SpaceKind::Round { .. }) {
                break;
            }
        }
        spaces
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

    /// A fact as a task in `id` sees it: the layers from Root in, but where
    /// a round lies between a layer and the space that made the fact: what
    /// a round told of a fact made outside it is provisional until the
    /// round is kept.
    pub(crate) fn held(&self, id: SpaceId, fact: Fact) -> Option<ValueId> {
        let mut seen: Vec<SpaceId> = self
            .holders
            .get(&fact)
            .into_iter()
            .flatten()
            .copied()
            .filter(|holder| self.within(id, *holder))
            .filter(|holder| match self.round_around(*holder) {
                Some(round) => self.made_inside(round, fact),
                None => true,
            })
            .collect();
        // Innermost first, as the chain of the spaces around is.
        seen.sort_by(|a, b| {
            if self
                .order
                .precedes(self.space(*b).labels.enter, self.space(*a).labels.enter)
            {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            }
        });
        self.held_in(&seen, fact)
    }

    /// `held`, by the walk of the spaces around: what the audit checks the
    /// index of holders against.
    pub(crate) fn held_by_walk(&self, id: SpaceId, fact: Fact) -> Option<ValueId> {
        let seen: Vec<SpaceId> = self
            .chain(id)
            .into_iter()
            .filter(|space| match self.round_around(*space) {
                Some(round) => self.made_inside(round, fact),
                None => true,
            })
            .collect();
        self.held_in(&seen, fact)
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
        if let Some(held) = self.held_in(&self.upto_round(id), fact)
            && self.improve(fact, held, value).is_none()
        {
            return false;
        }
        match self.space(id).layer.get(fact) {
            None => {
                self.space_mut(id).layer.set(fact, value);
                self.holders.entry(fact).or_default().push(id);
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
                .makers
                .get(&cell)
                .is_some_and(|maker| self.to_frame(id).contains(maker)),
            Fact::Unmade(_) => false,
        }
    }

    /// Made anywhere inside `id`: the hole's maker, or the block's try or
    /// space, is inside it.
    pub(crate) fn made_inside(&self, id: SpaceId, fact: Fact) -> bool {
        match fact {
            Fact::Owned { block, .. } => [self.tries.get(&block), self.block_spaces.get(&block)]
                .into_iter()
                .flatten()
                .any(|maker| self.within(*maker, id)),
            Fact::Made(cell) => self
                .makers
                .get(&cell)
                .is_some_and(|maker| self.within(*maker, id)),
            Fact::Unmade(_) => false,
        }
    }

    /// Made in a space around `id`, up to Root. A block's facts are made
    /// with its space, around every task of the block.
    pub(crate) fn made_around(&self, id: SpaceId, fact: Fact) -> bool {
        match fact {
            Fact::Owned { .. } => true,
            Fact::Made(cell) => self
                .makers
                .get(&cell)
                .is_some_and(|maker| self.within(id, *maker)),
            Fact::Unmade(_) => false,
        }
    }

    /// What the index of makers holds, from the spaces as they stand: a
    /// space's holes, its try, its block.
    pub(crate) fn index_space(&mut self, id: SpaceId) {
        for (fact, _) in self.space(id).layer.entries() {
            let holders = self.holders.entry(fact).or_default();
            if !holders.contains(&id) {
                holders.push(id);
            }
        }
        let made = self.space(id).made.clone();
        for cell in made {
            self.makers.insert(cell, id);
        }
        match self.space(id).kind {
            SpaceKind::Try(block) => {
                self.tries.insert(block, id);
            }
            SpaceKind::Block(question) => {
                let block = self.block_key_of(question);
                self.block_spaces.insert(block, id);
            }
            _ => {}
        }
    }

    /// A space gone from the index of makers.
    pub(crate) fn unindex_space(&mut self, id: SpaceId) {
        for (fact, _) in self.space(id).layer.entries() {
            if let Some(holders) = self.holders.get_mut(&fact) {
                holders.retain(|holder| *holder != id);
            }
        }
        let made = self.space(id).made.clone();
        for cell in made {
            if self.makers.get(&cell) == Some(&id) {
                self.makers.remove(&cell);
            }
        }
        match self.space(id).kind {
            SpaceKind::Try(block) if self.tries.get(&block) == Some(&id) => {
                self.tries.remove(&block);
            }
            SpaceKind::Block(question) => {
                let block = self.block_key_of(question);
                if self.block_spaces.get(&block) == Some(&id) {
                    self.block_spaces.remove(&block);
                }
            }
            _ => {}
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
