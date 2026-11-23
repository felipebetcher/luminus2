//! Spaces and the store (Machine.v "groups" and "the store").
//!
//! A space has its own layer of the store: each fact's join of what was
//! told in it. A read joins the layers from Root in; a tell is judged
//! against what is held and joined into its space's layer.
//!
//! Time, for now as Machine.v: O(the spaces around) to read or tell, and
//! O(every space) to find what is made inside a space.

use luminus_rules::Runs;
use std::any::TypeId;

use luminus_rules::{Answer, Asked, Cell, Refusal, Rules, ValueId};
use luminus_structures::Map;

use crate::names::{Key, Place};
use crate::{Machine, SpaceId, TaskId};
use luminus_structures::Label;

/// How a hole was made: what its maker said it is, and the place it was
/// made at, which no other live hole was made at (`Machine::audit`).
#[derive(Clone, Copy, Debug)]
pub struct Made {
    pub description: ValueId,
    pub at: Place,
}

/// A fact as the store holds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Fact {
    /// A fact a block owns, known by its kind, the block's key and its form.
    Owned {
        kind: TypeId,
        block: Key,
        form: ValueId,
    },
    /// A hole's binding, in each layer that binds it.
    Made(Cell),
    /// A cell named by a value no step made: nothing tells it.
    Unmade(ValueId),
    /// An action posted, by its key: a space that holds it, or a space
    /// around it, runs it no more (Machine.v `posted`).
    Posted(Key),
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
    pub run: Option<crate::Run>,
}

/// What a block's try met, in the log no step reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Failure {
    /// A tell the join or the fact refused.
    Conflict(Fact, ValueId),
    /// A requirement whose question answered otherwise: the question,
    /// the answer required, and what the question gave, a refusal kept as
    /// it refused.
    Unmet {
        question: Asked,
        required: ValueId,
        given: Answer,
    },
    /// The refusal its body answered.
    Refused(Refusal),
    /// What a task of a space refused as stuck waited on, where it waited
    /// on a fact, or a hole its script waited for the store around to bind;
    /// and what the maker of that hole said it is, read while its space
    /// lives, so whoever reads the log places the wait at what the hole
    /// stands for.
    Stuck {
        waited: Option<Fact>,
        described: Option<ValueId>,
    },
    /// An equation of two values told of `hole` that the language's rule
    /// found apart, with the refusal it gave.
    Unequal {
        hole: Cell,
        first: ValueId,
        second: ValueId,
        refused: Refusal,
    },
    /// A binding whose value reaches its own hole.
    Cycle(Cell, ValueId),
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

/// The nearest spaces of each kind around a space, kept so that none is
/// found by a walk of the spaces around. Each is the nearest strictly
/// around, where the space is not itself of that kind. A space made takes
/// them from the space around it; a trial put between a frame and what is
/// inside it, and a space that ends while what is inside it stands, change
/// them for the spaces that named what changed, and for no other.
#[derive(Clone, Copy, Debug)]
pub struct Nearest {
    /// The frame around, where the space is seen through (a trial, a
    /// round); none where it is a frame itself.
    pub frame: Option<SpaceId>,
    /// The attempt around, where the space is a round; none where it is
    /// not.
    pub attempt: Option<SpaceId>,
    /// The innermost round strictly around.
    pub round: Option<SpaceId>,
    /// The innermost trial strictly around.
    pub trial: Option<SpaceId>,
}

impl Nearest {
    pub const NONE: Nearest = Nearest {
        frame: None,
        attempt: None,
        round: None,
        trial: None,
    };
}

#[derive(Clone)]
pub struct Space {
    /// The place its body starts at: orders choices, and nothing else.
    pub name: Place,
    pub around: Option<SpaceId>,
    pub labels: Labels,
    pub nearest: Nearest,
    pub kind: SpaceKind,
    pub layer: Layer,
    /// The holes made in it, and how each was made: a description lives
    /// and dies with its hole, so a name given again after a space failed
    /// finds its own.
    pub made: Vec<Cell>,
    pub made_as: Map<Cell, Made>,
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
    /// a barrier chooses them.
    pub choices: std::collections::BinaryHeap<std::cmp::Reverse<crate::task::ChoiceKey>>,
    /// Each run a task in it posted, where the poster stood (Machine.v
    /// `posters`): joined into the space around where it is kept, gone
    /// where it is dropped.
    pub posters: Vec<Poster>,
    /// How many tasks inside it are active: they can step, or wait on a
    /// fact something outside its frame can still tell. It is stable where
    /// none is.
    pub active: u32,
    /// Each fact read whole it froze, with the value it held.
    pub frozen: Vec<(Fact, ValueId)>,
    /// The tasks that may wait inside it to read a fact it can freeze, as
    /// they were listed: one that has moved on since is passed over where
    /// they are read (`freezing.rs`).
    pub whole_readers: luminus_structures::Set<TaskId>,
    /// The holes made outside it that it binds and the view around it
    /// leaves unbound (`holes.rs`), and the spaces it is counted active in
    /// for them, each with when it was made.
    pub script: Vec<Cell>,
    pub script_counted: Vec<(SpaceId, u64)>,
}

impl Space {
    pub fn new(
        name: Place,
        around: Option<SpaceId>,
        kind: SpaceKind,
        labels: Labels,
        nearest: Nearest,
    ) -> Space {
        Space {
            name,
            around,
            labels,
            nearest,
            kind,
            layer: Layer::new(),
            made: Vec::new(),
            made_as: Map::new(),
            answer: None,
            ended_at: Place::EMPTY,
            waiter: None,
            born: 0,
            active: 0,
            members: Vec::new(),
            children: Vec::new(),
            choices: std::collections::BinaryHeap::new(),
            posters: Vec::new(),
            frozen: Vec::new(),
            whole_readers: luminus_structures::Set::new(),
            script: Vec::new(),
            script_counted: Vec::new(),
        }
    }
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// A space made inside `around`, after what is inside it already: it is
    /// born with the count of spaces made.
    pub(crate) fn add_space(&mut self, name: Place, around: SpaceId, kind: SpaceKind) -> SpaceId {
        let outer = self.space(around).labels;
        let enter = self.order.insert_before(outer.exit);
        let exit = self.order.insert_after(enter);
        let nearest = self.nearest_inside(around, kind);
        self.insert_space(Space::new(
            name,
            Some(around),
            kind,
            Labels { enter, exit },
            nearest,
        ))
    }

    /// The nearest spaces of each kind around a space of `kind` made in
    /// `around`.
    fn nearest_inside(&self, around: SpaceId, kind: SpaceKind) -> Nearest {
        let through = matches!(kind, SpaceKind::Trial | SpaceKind::Round { .. });
        let round = matches!(kind, SpaceKind::Round { .. });
        Nearest {
            frame: through.then(|| self.frame_of(around)),
            attempt: round.then(|| self.attempt_of(around)),
            round: self.round_around(around),
            trial: self.trial_around(around),
        }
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
        let nearest = self.nearest_inside(around, kind);
        let between = self.insert_space(Space::new(
            name,
            Some(around),
            kind,
            Labels { enter, exit },
            nearest,
        ));
        // What named the attempt `around` is in (itself, or the one around
        // a round) as its nearest attempt, or the trial around `around` as
        // its nearest trial, now names the trial between.
        let (attempt, trial) = (self.attempt_of(around), self.trial_around(around));
        let mut pending: Vec<SpaceId> = self
            .children_of(around)
            .into_iter()
            .filter(|child| *child != between)
            .collect();
        while let Some(inner) = pending.pop() {
            let nearest = self.space(inner).nearest;
            let mut changed = nearest;
            if nearest.attempt == Some(attempt) {
                changed.attempt = Some(between);
            }
            if nearest.trial == trial {
                changed.trial = Some(between);
            }
            let deeper = (nearest.attempt == Some(attempt))
                || (nearest.trial == trial && !matches!(self.space(inner).kind, SpaceKind::Trial));
            self.space_mut(inner).nearest = changed;
            if deeper {
                pending.extend(self.children_of(inner));
            }
        }
        between
    }

    /// `gone` ends while what was inside it, `inside`, stands, now inside
    /// `around`: what named `gone` as its nearest of a kind names
    /// `around`'s. A loop over the spaces that named it.
    pub(crate) fn name_around_instead(
        &mut self,
        gone: SpaceId,
        inside: Vec<SpaceId>,
        around: SpaceId,
    ) {
        let replacement = Nearest {
            frame: Some(self.frame_of(around)),
            attempt: Some(self.attempt_of(around)),
            round: self.round_around(around),
            trial: self.trial_around(around),
        };
        let mut pending = inside;
        while let Some(inner) = pending.pop() {
            let nearest = self.space(inner).nearest;
            let mut changed = nearest;
            let mut deeper = false;
            if nearest.frame == Some(gone) {
                changed.frame = replacement.frame;
                deeper = true;
            }
            if nearest.attempt == Some(gone) {
                changed.attempt = replacement.attempt;
                deeper = true;
            }
            if nearest.round == Some(gone) {
                changed.round = replacement.round;
                deeper = true;
            }
            if nearest.trial == Some(gone) {
                changed.trial = replacement.trial;
                deeper = true;
            }
            if deeper {
                self.space_mut(inner).nearest = changed;
                pending.extend(self.children_of(inner));
            }
        }
    }

    fn insert_space(&mut self, mut space: Space) -> SpaceId {
        self.born += 1;
        space.born = self.born;
        let around = space.around;
        let id = self.spaces.insert(space);
        self.mark_stable(id);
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
        self.space(id).nearest.frame.unwrap_or(id)
    }

    /// The attempt `id` is in: the nearest space around it that is not a
    /// round. A conflict fails it, and it chooses the choices made in it.
    pub(crate) fn attempt_of(&self, id: SpaceId) -> SpaceId {
        self.space(id).nearest.attempt.unwrap_or(id)
    }

    /// The innermost round at or around `id`.
    pub(crate) fn round_around(&self, id: SpaceId) -> Option<SpaceId> {
        match self.space(id).kind {
            SpaceKind::Round { .. } => Some(id),
            _ => self.space(id).nearest.round,
        }
    }

    /// The innermost trial at or around `id`.
    pub(crate) fn trial_around(&self, id: SpaceId) -> Option<SpaceId> {
        match self.space(id).kind {
            SpaceKind::Trial => Some(id),
            _ => self.space(id).nearest.trial,
        }
    }

    /// Whether `inner` is between `id` and its frame: `id`, its frame, or
    /// a space between the two.
    pub(crate) fn to_frame_holds(&self, id: SpaceId, inner: SpaceId) -> bool {
        self.within(id, inner) && self.within(inner, self.frame_of(id))
    }

    /// `frame_of`, by the walk of the spaces around: what the audit checks
    /// the nearest spaces against.
    pub(crate) fn frame_of_by_walk(&self, id: SpaceId) -> SpaceId {
        self.chain(id)
            .into_iter()
            .find(|space| !self.through(*space))
            .unwrap_or(id)
    }

    /// `attempt_of`, by the walk of the spaces around.
    pub(crate) fn attempt_of_by_walk(&self, id: SpaceId) -> SpaceId {
        self.chain(id)
            .into_iter()
            .find(|space| !matches!(self.space(*space).kind, SpaceKind::Round { .. }))
            .unwrap_or(id)
    }

    /// `round_around`, by the walk of the spaces around.
    pub(crate) fn round_around_by_walk(&self, id: SpaceId) -> Option<SpaceId> {
        self.chain(id)
            .into_iter()
            .find(|space| matches!(self.space(*space).kind, SpaceKind::Round { .. }))
    }

    /// `trial_around`, by the walk of the spaces around.
    pub(crate) fn trial_around_by_walk(&self, id: SpaceId) -> Option<SpaceId> {
        self.chain(id)
            .into_iter()
            .find(|space| matches!(self.space(*space).kind, SpaceKind::Trial))
    }

    /// The spaces a tell in `id` is judged against, by the walk: from `id`
    /// out to the innermost round, or to Root where there is none.
    pub(crate) fn upto_round_by_walk(&self, id: SpaceId) -> Vec<SpaceId> {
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
            Fact::Owned { kind, form, .. } => self.rules.improve(kind, form, old, new, self.world),
            Fact::Made(_) | Fact::Unmade(_) | Fact::Posted(_) => (old == new).then_some(old),
        }
    }

    pub(crate) fn is_final(&self, fact: Fact, value: ValueId) -> bool {
        match fact {
            Fact::Owned { kind, form, .. } => self.rules.is_final(kind, form, value, self.world),
            Fact::Made(_) | Fact::Unmade(_) | Fact::Posted(_) => true,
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
        let seen = self.seen_holders(id, fact);
        self.held_in(&seen, fact)
    }

    /// Whether the layers a read in `id` sees of `fact` join with no
    /// refusal, as Machine.v's read assumes of a reached machine
    /// (`scratchpad/proof/rules/Invariants.v`, `reads_join`).
    pub(crate) fn reads_join(&self, id: SpaceId, fact: Fact) -> bool {
        self.seen_holders(id, fact)
            .iter()
            .rev()
            .try_fold(None, |outer, space| {
                match (self.space(*space).layer.get(fact), outer) {
                    (Some(inner), Some(outer)) => self.improve(fact, outer, inner).map(Some),
                    (Some(inner), None) => Some(Some(inner)),
                    (None, outer) => Some(outer),
                }
            })
            .is_some()
    }

    /// The spaces whose layer a read in `id` sees of `fact`, innermost
    /// first.
    fn seen_holders(&self, id: SpaceId, fact: Fact) -> Vec<SpaceId> {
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
        self.innermost_first(&mut seen);
        seen
    }

    /// What the layers from `id` out to the innermost round hold of `fact`:
    /// what a tell in `id` is judged against. By the holders of the fact.
    pub(crate) fn held_upto_round(&self, id: SpaceId, fact: Fact) -> Option<ValueId> {
        let round = self.round_around(id);
        let mut seen: Vec<SpaceId> = self
            .holders
            .get(&fact)
            .into_iter()
            .flatten()
            .copied()
            .filter(|holder| self.within(id, *holder))
            .filter(|holder| round.is_none_or(|round| self.within(*holder, round)))
            .collect();
        self.innermost_first(&mut seen);
        self.held_in(&seen, fact)
    }

    /// Spaces on one chain, innermost first: the later its entry, the
    /// sooner.
    fn innermost_first(&self, spaces: &mut [SpaceId]) {
        spaces.sort_by(|a, b| {
            if self
                .order
                .precedes(self.space(*b).labels.enter, self.space(*a).labels.enter)
            {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            }
        });
    }

    /// `held`, by the walk of the spaces around: what the audit checks the
    /// index of holders against.
    pub(crate) fn held_by_walk(&self, id: SpaceId, fact: Fact) -> Option<ValueId> {
        let seen: Vec<SpaceId> = self
            .chain(id)
            .into_iter()
            .filter(|space| match self.round_around_by_walk(*space) {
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
            Fact::Made(_) | Fact::Unmade(_) | Fact::Posted(_) => self.held(task.space, fact),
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
        if let Some(held) = self.held_upto_round(id, fact)
            && self.improve(fact, held, value).is_none()
        {
            return false;
        }
        match self.space(id).layer.get(fact) {
            None => {
                self.space_mut(id).layer.set(fact, value);
                self.holders.entry(fact).or_default().push(id);
                self.wake(fact);
                self.note_written(fact);
                true
            }
            Some(old) => match self.improve(fact, old, value) {
                Some(joined) => {
                    if joined != old {
                        self.space_mut(id).layer.set(fact, joined);
                        self.wake(fact);
                        self.note_written(fact);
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
                .makers_of(cell)
                .iter()
                .any(|maker| self.to_frame_holds(id, *maker)),
            Fact::Unmade(_) | Fact::Posted(_) => false,
        }
    }

    /// Where a tell of `fact` in `id` is taken into `id`'s layer
    /// (Machine.v `takes_tell`): `fact` made in its frame or, for a block's
    /// fact read whole, the frame inside the block's try. What a space
    /// tells of such a fact is what its rules found: kept with the space,
    /// or dropped with it. Every read of it waits for the try to freeze
    /// it, and its join is a union, which cannot refuse, so the order the
    /// spaces inside end in does not show.
    pub(crate) fn takes_tell(&self, id: SpaceId, fact: Fact) -> bool {
        self.made_here(id, fact)
            || match fact {
                Fact::Owned { block, .. } => {
                    self.whole(fact).is_some()
                        && self
                            .tries
                            .get(&block)
                            .is_some_and(|try_| self.within(self.frame_of(id), *try_))
                }
                Fact::Made(_) | Fact::Unmade(_) | Fact::Posted(_) => false,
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
                .makers_of(cell)
                .iter()
                .any(|maker| self.within(*maker, id)),
            Fact::Unmade(_) | Fact::Posted(_) => false,
        }
    }

    /// Made in a space around `id`, up to Root. A block's facts are made
    /// with its space, around every task of the block.
    pub(crate) fn made_around(&self, id: SpaceId, fact: Fact) -> bool {
        match fact {
            Fact::Owned { .. } => true,
            Fact::Made(cell) => self.maker_around(id, cell).is_some(),
            Fact::Unmade(_) | Fact::Posted(_) => false,
        }
    }

    /// The spaces `cell` was made in: one on each line.
    pub(crate) fn makers_of(&self, cell: Cell) -> &[SpaceId] {
        self.makers.get(&cell).map_or(&[], Vec::as_slice)
    }

    /// The space around `id`, or `id`, that made `cell`.
    pub(crate) fn maker_around(&self, id: SpaceId, cell: Cell) -> Option<SpaceId> {
        self.makers_of(cell)
            .iter()
            .copied()
            .find(|maker| self.within(id, *maker))
    }

    /// Hole `cell` made in `id`, as `made` says: a space inside `id` that
    /// made it, by a run of the same action, gives it up, so a hole stands
    /// in one space of each line, the outermost that made it (Machine.v
    /// `made_out`).
    pub(crate) fn made_out(&mut self, id: SpaceId, cell: Cell, made: Made) {
        let inside: Vec<SpaceId> = self
            .makers_of(cell)
            .iter()
            .copied()
            .filter(|maker| *maker != id && self.within(*maker, id))
            .collect();
        for maker in &inside {
            let space = self.space_mut(*maker);
            space.made.retain(|made| *made != cell);
            space.made_as.remove(&cell);
        }
        let makers = self.makers.entry(cell).or_default();
        makers.retain(|maker| !inside.contains(maker));
        if !makers.contains(&id) {
            makers.push(id);
            let space = self.space_mut(id);
            space.made.push(cell);
            space.made_as.insert(cell, made);
        }
        // A space inside `id` that binds the hole binds a hole made
        // outside it now: its script, where the view around leaves the
        // hole unbound. It happens only where a hole moves out, so the
        // script is read again from the layer.
        let binders: Vec<SpaceId> = self
            .holders
            .get(&Fact::Made(cell))
            .into_iter()
            .flatten()
            .copied()
            .filter(|binder| *binder != id && self.within(*binder, id))
            .collect();
        for binder in binders {
            let script = self.script_by_scan(binder);
            if self.space(binder).script != script {
                self.space_mut(binder).script = script;
                self.recount_script(binder);
            }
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
        for (fact, _) in self.space(id).frozen.clone() {
            let freezers = self.freezers.entry(fact).or_default();
            if !freezers.contains(&id) {
                freezers.push(id);
            }
        }
        let made = self.space(id).made.clone();
        for cell in made {
            let makers = self.makers.entry(cell).or_default();
            if !makers.contains(&id) {
                makers.push(id);
            }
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
    /// `id` among the spaces that may be stable.
    pub(crate) fn mark_stable(&mut self, id: SpaceId) {
        let entry = self.space(id).labels.enter;
        self.stable.insert(&self.order, entry, id);
    }

    pub(crate) fn unindex_space(&mut self, id: SpaceId) {
        let entry = self.space(id).labels.enter;
        self.stable.remove(&self.order, entry);
        for (fact, _) in self.space(id).layer.entries() {
            if let Some(holders) = self.holders.get_mut(&fact) {
                holders.retain(|holder| *holder != id);
            }
        }
        for (fact, _) in self.space(id).frozen.clone() {
            if let Some(freezers) = self.freezers.get_mut(&fact) {
                freezers.retain(|freezer| *freezer != id);
                if freezers.is_empty() {
                    self.freezers.remove(&fact);
                }
            }
        }
        let made = self.space(id).made.clone();
        for cell in made {
            if let Some(makers) = self.makers.get_mut(&cell) {
                makers.retain(|maker| *maker != id);
                if makers.is_empty() {
                    self.makers.remove(&cell);
                }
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
            Fact::Owned { kind, form, .. } => {
                !self.rules.holds_a_hole(kind, form, value, self.world)
            }
            Fact::Made(_) | Fact::Unmade(_) | Fact::Posted(_) => true,
        }
    }

    /// A fact no step can tell: a cell that is not a hole.
    pub(crate) fn untold(&self, fact: Fact) -> bool {
        match fact {
            Fact::Made(cell) => !cell.is_hole(),
            Fact::Unmade(_) => true,
            Fact::Owned { .. } | Fact::Posted(_) => false,
        }
    }

    pub(crate) fn has_left(&self, fact: Fact) -> bool {
        match fact {
            Fact::Owned { block, .. } => self.gone(block),
            Fact::Made(_) | Fact::Unmade(_) | Fact::Posted(_) => false,
        }
    }
}

/// A run an action's poster posted, and where the poster stood: its steps
/// outermost first, inside the run it stood in where it stood in one,
/// with that run's name. Where a run stands follows which of its posters
/// ran it first; the least place of its posters does not.
#[derive(Clone, Debug)]
pub struct Poster {
    pub run: crate::Key,
    pub inside: Vec<u32>,
    pub outer: Option<crate::Key>,
}
