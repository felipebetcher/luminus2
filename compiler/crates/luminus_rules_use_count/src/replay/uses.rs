//! The count of uses (`language/theory.md`, Classes; `language/syntax.md`,
//! `match`, Usage): a value of a type used once is used exactly once on
//! every path, and an erased value is used nowhere a value must exist.
//!
//! **A state that a use changes.** Each local held `linear` or `tracked`
//! has one slot: not used, or used at a place; a record used by its
//! fields has a slot for each field a path names. A use fills the slot,
//! and a second use is refused where it stands, with the place of the
//! first. Nothing is summed and no set of uses is kept for a term, so a
//! use costs O(1) whatever the number of locals in scope. This is the
//! input and output context of linear logic programming (Cervesato, Hodas
//! and Pfenning, "Efficient resource management for linear logic proof
//! search", 2000) and the move paths of rustc's borrow checker, not the
//! list of uses that Idris 2 counts at each binder (`Core/LinearCheck.idr`,
//! `count`: a scan of the list for each binder).
//!
//! **Records.** A field read of a local is a use of that field alone,
//! and the slot of the local splits. A pattern that opens a local uses
//! nothing of it: each name it binds is that field of the local's slot,
//! and a field it leaves out stays in the local, so the scope of the
//! local answers for every field. A `match` on a value of several
//! constructors is one use of the value, and its fields are new slots.
//! Where a branch used a record bound before its `match` by its fields,
//! each field held once among them, the record counts used whole there,
//! so it agrees with a branch that used it whole (`whole_by_fields`). In
//! the branch `.C` of a `match` on a local, the local is `.C` of the
//! fields the branch binds, so a path through it is a path through the
//! field, one slot with the name the pattern gives it (the engine's
//! `through_refined`), and the local used whole is a use of each field
//! in the program, as the name `pattern as name` gives it is
//! (`language/memory.md`, Records; `language/syntax.md`, `as`; the
//! engine's `refined_fields`).
//!
//! **Where paths meet.** A branch runs on a trail of the slots it filled.
//! At its end each is stamped with the number of its `match` and counted,
//! and emptied again; a slot that not every branch filled is the error
//! "used by one branch and not another", and the others are filled once
//! more for what follows. The cost is the uses the branches write,
//! whatever the number of branches and of locals in scope; a bit set for
//! each branch, as rustc's dataflow keeps, costs the locals times the
//! branches. A path where control never gets past (the engine's
//! `never_returns`) owes nothing it leaves unused, but the value that
//! ended it.
//!
//! **A look** (`looks.rs`) fills no slot. It asks that each of its
//! tokens is held in the program, each once, and that none was used
//! before the point the look needs them together: where it stands, for
//! the load of a tag; where the last of them was bound, for one where
//! nothing runs. Each binding and each use takes the next tick of a clock,
//! and a slot keeps the tick of its local's binding and of its use, so the
//! question is a comparison of ticks.
//!
//! Time: O(1) for each use, and for a record used by its fields, its
//! fields once where its scope ends. Space: one slot for each local
//! bound, and one for each field a path names.

use super::{Analysis, At, Entered, Paths, Rule, Using};
use crate::constant::CountReads;
use crate::faults::Fault;
use crate::layer::Counting;
use crate::log::{Event, SubjectKind};
use crate::paths::fills;
use crate::value::{Local, Origin, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_structures::{Map, Trail, TrailMark};

#[cfg(test)]
mod undone;

/// What a `match` counted at a slot: its number, how many of its branches
/// used the slot, and where one did, with the event of that use.
type Counted = (u32, u32, Option<Spot>, u32, u32);

/// A slot of the count, by its place among them: a type of its own, so
/// it is not taken for a binder or a field, each a bare number here.
type Slot = luminus_structures::Id<Node>;

/// The slot of a local, or of a field of one.
#[derive(Clone, Copy, Debug)]
struct Node {
    used: Option<Spot>,
    /// The event of the use that filled it, `u32::MAX` where no event
    /// is one use: a default branch's, given back the scrutinee.
    used_event: u32,
    /// The time of the binding its local came in by, and of its use
    /// where it is used (`Uses::clock`).
    born: u32,
    used_at: u32,
    field: u32,
    parent: Option<Slot>,
    first_child: Option<Slot>,
    next: Option<Slot>,
    /// The binder of the local it is a part of.
    binder: u32,
    /// The `match` whose branches were last counted here, how many of
    /// them used it, and where one did.
    stamp: u32,
    agree: u32,
    joined: Option<Spot>,
    joined_event: u32,
    /// The time of the use in the first branch that used it, the
    /// earliest, as the branches are read in order: what is bound after
    /// the `match` comes in after it. A binding of a branch, which only
    /// a question asked past the `match` names, is read as after a use
    /// in any branch before it, so the time of a branch whose use came
    /// after the binding never makes two tokens in hand together.
    joined_at: u32,
}

/// What the count keeps of a `match` whose branches run.
#[derive(Clone, Debug)]
struct Branches {
    trail: usize,
    /// The binders bound before it: one bound inside is of one branch.
    binders: usize,
    bound: usize,
    scoped: usize,
    /// The slots its branches filled, each with what the `match` around
    /// it had counted there, which stands again where this one ends.
    touched: Vec<(Slot, Counted)>,
    /// Where the first branch that returns ends.
    first_end: Option<Spot>,
    /// The slot of the scrutinee that the default branch in work was
    /// given back, with where the `match` had used it.
    given_back: Option<(Slot, Spot)>,
    /// How many records stood opened on the path where it began, and
    /// those its branches that returned opened (`opened_on_path`).
    opened: usize,
    opened_by_branches: Vec<Slot>,
}

pub(super) struct Uses {
    // tidy(table): no answer: the nodes of the uses, in one replay of a log
    nodes: luminus_structures::Table<Node>,
    /// The slot of each binder.
    slots: Vec<Slot>,
    /// The slots filled since the innermost `match` started.
    trail: Vec<Slot>,
    /// The binders in scope that are checked where their scope ends.
    bound: Vec<u32>,
    /// Every binder in scope, a name a pattern gives a field among them,
    /// in the order bound: a branch or a function that ends closes those
    /// bound inside it. A slot is named by these alone (`slotted`).
    scoped: Vec<u32>,
    /// The slot each subject that was taken apart filled, by its event.
    // tidy(table): no answer: the slot each subject taken apart filled, in one replay of a log
    taken: Map<u32, Slot>,
    /// The slot of each record a pattern opened, by the event of its
    /// subject: its fields stay in it.
    // tidy(table): no answer: the slot of each record a pattern opened, in one replay of a log
    opened: Map<u32, Slot>,
    /// The slots of the records opened on the path to here: one opened in
    /// a branch is put aside where the branch ends, and stands again
    /// where its `match` ends, where the branch returned.
    opened_on_path: Vec<Slot>,
    branches: Vec<Branches>,
    /// Where `bound` and `scoped` stood where each function around began.
    functions: Vec<(usize, usize)>,
    /// The count of bindings and uses so far: a look asks whether a token
    /// was used before another came in (`looked`).
    clock: u32,
    /// What undoes each change made since a mark, where a driver marked
    /// one; nothing is kept where none did (`UsesUndo`).
    changes: Trail<UsesUndo>,
    /// The first unknown a class waited on where the search's driver
    /// read a choice in place of its answer (`search.rs`), which it takes
    /// after each event.
    pub(super) waited: Option<luminus_terms::Unknown>,
}

/// What the slot of a token is where the search stands, as the search's
/// driver reads it: in hand, or why not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slotted {
    /// Its local is bound before the log, or on no path the driver read.
    Unbound,
    /// Its local is held free or ghost where it is bound, as a binding
    /// the checker computes: it holds no slot, and what it holds is in
    /// hand by the locals its value names.
    Free,
    /// A use on the path filled it, a whole above it or a part below it.
    Spent,
    /// It is held once and bound in a function around the innermost one,
    /// which reads it only as it is given it (`JoinCaptured`).
    Captured,
    /// It is bound around a lambda the search stands in, with no join
    /// point between: the lambda's environment reads it, where the search
    /// offers it there (`luminus_checker`, `environment.rs`).
    AroundLambda,
    /// A statement opened it into names: its fields are those names.
    Opened,
    /// It is under a part opened into names, read through them.
    ThroughNames,
    /// It is the slot of another binder, the name a pattern or a branch
    /// gave it.
    Named(Local),
    /// A token in hand.
    Live,
}

impl Slotted {
    /// Whether the token is in hand: live, bound where no use of the log
    /// can have spent it, or around a lambda whose environment may read
    /// it.
    #[must_use]
    pub fn in_hand(self) -> bool {
        matches!(self, Self::Live | Self::Unbound | Self::AroundLambda)
    }
}

/// What undoes one change of `Uses`, the last first, to the state it
/// found (as `PathsUndo` of the paths). The final run marks nothing, and
/// keeps nothing.
#[derive(Debug)]
enum UsesUndo {
    Made,
    Node(Slot, Node),
    Slot,
    Filled,
    Unfilled(usize, Slot),
    Split(Vec<Slot>),
    Bound,
    Closed(Vec<u32>),
    Scoped,
    Unscoped(Vec<u32>),
    Taken(u32, Option<Slot>),
    Opened(u32, Option<Slot>),
    BranchesBegan,
    Touched,
    FirstEnd(Option<Spot>),
    GivenBack(Option<(Slot, Spot)>),
    OpenedOnPath(usize),
    PutAside(Vec<Slot>),
    OpenedByBranches(usize),
    BranchesEnded(Branches),
    FunctionBegan,
    FunctionEnded((usize, usize)),
    Clock(u32),
}

impl Uses {
    pub(super) fn new() -> Self {
        Self {
            nodes: luminus_structures::Table::new(),
            slots: Vec::new(),
            trail: Vec::new(),
            bound: Vec::new(),
            scoped: Vec::new(),
            taken: Map::default(),
            opened: Map::default(),
            opened_on_path: Vec::new(),
            waited: None,
            branches: Vec::new(),
            functions: Vec::new(),
            clock: 0,
            changes: Trail::new(),
        }
    }

    /// From here, each change is kept, to go back to (`back`). O(1).
    pub(super) fn mark(&mut self) -> TrailMark {
        self.changes.mark()
    }

    /// Undoes each change made since `mark`, the last first. O(the
    /// changes since).
    pub(super) fn back(&mut self, mark: TrailMark) {
        let mut changes = std::mem::take(&mut self.changes);
        changes.back(mark, |undo| self.undo(undo));
        self.changes = changes;
    }

    fn undo(&mut self, undo: UsesUndo) {
        match undo {
            UsesUndo::Made => self.nodes.truncate(self.nodes.len().saturating_sub(1)),
            UsesUndo::Node(slot, node) => self.nodes[slot] = node,
            UsesUndo::Slot => {
                self.slots.pop();
            }
            UsesUndo::Filled => {
                self.trail.pop();
            }
            UsesUndo::Unfilled(at, slot) => self.trail.insert(at, slot),
            UsesUndo::Split(filled) => self.trail.extend(filled),
            UsesUndo::Bound => {
                self.bound.pop();
            }
            UsesUndo::Closed(bound) => self.bound.extend(bound),
            UsesUndo::Scoped => {
                self.scoped.pop();
            }
            UsesUndo::Unscoped(scoped) => self.scoped.extend(scoped),
            UsesUndo::Taken(event, before) => {
                match before {
                    Some(slot) => self.taken.insert(event, slot),
                    None => self.taken.remove(&event),
                };
            }
            UsesUndo::Opened(event, before) => {
                match before {
                    Some(slot) => self.opened.insert(event, slot),
                    None => self.opened.remove(&event),
                };
            }
            UsesUndo::BranchesBegan => {
                self.branches.pop();
            }
            UsesUndo::Touched => {
                if let Some(innermost) = self.branches.last_mut() {
                    innermost.touched.pop();
                }
            }
            UsesUndo::FirstEnd(before) => {
                if let Some(innermost) = self.branches.last_mut() {
                    innermost.first_end = before;
                }
            }
            UsesUndo::GivenBack(before) => {
                if let Some(innermost) = self.branches.last_mut() {
                    innermost.given_back = before;
                }
            }
            UsesUndo::BranchesEnded(ended) => self.branches.push(ended),
            UsesUndo::FunctionBegan => {
                self.functions.pop();
            }
            UsesUndo::FunctionEnded(bound) => self.functions.push(bound),
            UsesUndo::Clock(clock) => self.clock = clock,
            UsesUndo::OpenedOnPath(length) => self.opened_on_path.truncate(length),
            UsesUndo::PutAside(opened) => self.opened_on_path.extend(opened),
            UsesUndo::OpenedByBranches(length) => {
                if let Some(innermost) = self.branches.last_mut() {
                    innermost.opened_by_branches.truncate(length);
                }
            }
        }
    }

    /// Keeps the slot `node` as it stands, before a change of it.
    fn touch(&mut self, node: Slot) {
        let nodes = &self.nodes;
        self.changes.record(|| UsesUndo::Node(node, nodes[node]));
    }

    /// The next tick of the clock.
    fn tick(&mut self) -> u32 {
        let clock = self.clock;
        self.changes.record(|| UsesUndo::Clock(clock));
        self.clock += 1;
        self.clock
    }

    /// A slot filled since the innermost `match` began.
    fn filled(&mut self, node: Slot) {
        self.trail.push(node);
        self.changes.record(|| UsesUndo::Filled);
    }

    /// The state, but the changes kept, to compare.
    #[cfg(test)]
    fn state(&self) -> String {
        let nodes: Vec<&Node> = (0..self.nodes.len())
            .map(|index| &self.nodes[Slot::from_index(index)])
            .collect();
        format!(
            "{nodes:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {}",
            self.opened_on_path,
            self.slots,
            self.trail,
            self.bound,
            self.taken,
            self.opened,
            self.branches,
            self.functions,
            self.clock
        )
    }

    /// The slot of the binder `binder`.
    #[cfg(test)]
    fn slot(&self, binder: u32) -> Slot {
        self.slots[binder as usize]
    }

    /// The function begun last ends: where `bound` and `scoped` stood
    /// where it began.
    fn function_closes(&mut self) -> Rule<(usize, usize)> {
        let bound = self.functions.pop().ok_or(Wrong::malformed())?;
        self.changes.record(|| UsesUndo::FunctionEnded(bound));
        Ok(bound)
    }

    /// The binder `binder` comes in: a slot of its own, or the field of
    /// the slot of a record a pattern opened. A field of a record that
    /// has a slot is that part of the slot: the record keeps the fields
    /// no name takes, and its scope answers for them all.
    fn bind(&mut self, binder: u32, opened: Option<(Slot, u32)>) {
        self.tick();
        let node = match opened {
            Some((whole, field)) => self.part(whole, field),
            None => {
                self.bound.push(binder);
                self.changes.record(|| UsesUndo::Bound);
                self.node(binder, None)
            }
        };
        self.slots.push(node);
        self.changes.record(|| UsesUndo::Slot);
        self.scoped.push(binder);
        self.changes.record(|| UsesUndo::Scoped);
    }

    /// The binders bound since `from`, out of scope.
    fn close_bound(&mut self, from: usize) -> Vec<u32> {
        let closed = self.bound.split_off(from);
        self.changes.record(|| UsesUndo::Closed(closed.clone()));
        closed
    }

    /// The slots filled since `from`, taken off the trail.
    fn split_filled(&mut self, from: usize) -> Vec<Slot> {
        let filled = self.trail.split_off(from);
        self.changes.record(|| UsesUndo::Split(filled.clone()));
        filled
    }

    /// The slot filled `at` on the trail is none the branch filled.
    fn unfill(&mut self, at: usize) {
        let removed = self.trail.remove(at);
        self.changes.record(|| UsesUndo::Unfilled(at, removed));
    }

    /// The subject of the event `event` taken apart fills `node`.
    fn takes(&mut self, event: u32, node: Slot) {
        let before = self.taken.insert(event, node);
        self.changes.record(|| UsesUndo::Taken(event, before));
    }

    /// The record a pattern opened at the event `event` is `node`.
    fn opens(&mut self, event: u32, node: Slot) {
        let before = self.opened.insert(event, node);
        self.changes.record(|| UsesUndo::Opened(event, before));
    }

    /// The innermost `match` counts `node`, where the `match` around had
    /// counted `around`.
    fn touched(&mut self, node: Slot, around: Counted) {
        if let Some(innermost) = self.branches.last_mut() {
            innermost.touched.push((node, around));
            self.changes.record(|| UsesUndo::Touched);
        }
    }

    /// The first branch of the innermost `match` that returns ends at
    /// `place`.
    fn first_end(&mut self, place: Spot) {
        if let Some(innermost) = self.branches.last_mut() {
            let before = innermost.first_end.replace(place);
            self.changes.record(|| UsesUndo::FirstEnd(before));
        }
    }

    /// The innermost `match`'s default branch is given back `given_back`.
    fn give_back(&mut self, given_back: Option<(Slot, Spot)>) -> Rule<Option<(Slot, Spot)>> {
        let branches = self.branches.last_mut().ok_or(Wrong::malformed())?;
        let before = std::mem::replace(&mut branches.given_back, given_back);
        self.changes.record(|| UsesUndo::GivenBack(before));
        Ok(before)
    }

    /// A new slot of a binder: of the local itself, or of a field of the
    /// slot `under`, by its number among the fields.
    fn node(&mut self, binder: u32, under: Option<(Slot, u32)>) -> Slot {
        let (parent, field) = (
            under.map(|(parent, _)| parent),
            under.map_or(0, |(_, field)| field),
        );
        let born = parent.map_or(self.clock, |parent| self.nodes[parent].born);
        self.changes.record(|| UsesUndo::Made);
        self.nodes.push(Node {
            used: None,
            used_event: u32::MAX,
            born,
            used_at: 0,
            field,
            parent,
            first_child: None,
            next: None,
            binder,
            stamp: 0,
            agree: 0,
            joined: None,
            joined_event: u32::MAX,
            joined_at: 0,
        })
    }

    fn child(&self, node: Slot, field: u32) -> Option<Slot> {
        let mut at = self.nodes[node].first_child;
        while let Some(child) = at {
            if self.nodes[child].field == field {
                return Some(child);
            }
            at = self.nodes[child].next;
        }
        None
    }

    /// Where the slot of a local at a path, a whole above it or a part
    /// below it, is filled on the path to here by a use `logged` says
    /// was logged when an answer was asked: the replay's reading of what
    /// the search's driver answered here (`paths/questions.rs`, `Answer`).
    /// O(the nodes above and under it).
    // tidy(ends): the slots of a local, a tree, as in `earliest_use`
    pub(super) fn spent_by(
        &self,
        paths: &Paths,
        (local, path): (Local, &[u32]),
        (whole, before): (bool, Option<u32>),
        logged: impl Fn(u32) -> bool,
    ) -> Option<Spot> {
        let filled = |node: Slot| {
            let entry = &self.nodes[node];
            entry.used.filter(|_| {
                logged(entry.used_event) && before.is_none_or(|tick| entry.used_at < tick)
            })
        };
        let binder = *paths.of_local.get(&local)?;
        let mut node = *self.slots.get(binder as usize)?;
        // The local is itself a part, as a field a pattern bound out of
        // what it opened: a whole above it filled spends it too. Where not
        // `whole`, only a use that read a field of the local counts.
        let mut above = whole.then_some(node);
        while let Some(at) = above {
            if let Some(place) = filled(at) {
                return Some(place);
            }
            above = self.nodes[at].parent;
        }
        for &field in path {
            node = self.child(node, field)?;
            if let Some(place) = filled(node) {
                return Some(place);
            }
        }
        let mut pending = vec![self.nodes[node].first_child];
        while let Some(at) = pending.pop() {
            let Some(child) = at else {
                continue;
            };
            if let Some(place) = filled(child) {
                return Some(place);
            }
            pending.push(self.nodes[child].next);
            pending.push(self.nodes[child].first_child);
        }
        None
    }

    /// The tick its binding took of the clock, of a local the replay
    /// binds (`clock`). O(1).
    pub(super) fn born(&self, paths: &Paths, local: Local) -> Option<u32> {
        let binder = *paths.of_local.get(&local)?;
        let node = *self.slots.get(binder as usize)?;
        Some(self.nodes[node].born)
    }

    /// What the slot of a local at a path is where the engine stands, the
    /// path read through the refinements in force already: a token in
    /// hand, or why not (`Slotted`). O(the path, the parts opened on the
    /// path, the nodes above and under it, and the binders for a name).
    pub(super) fn slotted(&self, paths: &Paths, local: Local, path: &[u32]) -> Slotted {
        let Some(&binder) = paths.of_local.get(&local) else {
            return Slotted::Unbound;
        };
        let Some(&root) = self.slots.get(binder as usize) else {
            return Slotted::Unbound;
        };
        if !paths.binders[binder as usize].held.once() {
            return Slotted::Free;
        }
        let mut node = root;
        let mut whole = true;
        for depth in 0..=path.len() {
            if self.opened_on_path.contains(&node) {
                return if depth == path.len() {
                    Slotted::Opened
                } else {
                    Slotted::ThroughNames
                };
            }
            let Some(&field) = path.get(depth) else {
                break;
            };
            match self.child(node, field) {
                Some(child) => node = child,
                None => {
                    whole = false;
                    break;
                }
            }
        }
        if whole && !path.is_empty() {
            let named =
                self.scoped.iter().rev().find(|&&other| {
                    other != binder && self.slots.get(other as usize) == Some(&node)
                });
            if let Some(&other) = named {
                return Slotted::Named(paths.binders[other as usize].local);
            }
        }
        if self
            .spent_by(paths, (local, path), (true, None), |_| true)
            .is_some()
        {
            return Slotted::Spent;
        }
        // Bound around a function the search stands in: around a lambda
        // where every function between is a lambda, whose environment
        // reads it at the lambda's edge; else a join point between takes
        // it, and its binder stands for it there.
        let entry = &paths.binders[binder as usize];
        let around = (paths.functions.len() as u32).saturating_sub(entry.depth);
        let lambdas = paths
            .closures
            .iter()
            .rev()
            .take_while(|&&closure| closure >= entry.depth)
            .count() as u32;
        if around > 0 && lambdas == around {
            return Slotted::AroundLambda;
        }
        if around > 0 && entry.held.once() {
            return Slotted::Captured;
        }
        Slotted::Live
    }

    /// The first use found in the parts of a node, in the order of the
    /// parts and each before its own: a walk with a stack of its own, so
    /// a path of many fields nests nothing. O(the nodes under it).
    // tidy(ends): the slots of a local, a tree, as in `earliest_use`
    fn used_below(&self, node: Slot) -> Option<Spot> {
        let mut pending = vec![self.nodes[node].first_child];
        while let Some(at) = pending.pop() {
            let Some(child) = at else {
                continue;
            };
            let found = self.nodes[child].used;
            if found.is_some() {
                return found;
            }
            pending.push(self.nodes[child].next);
            pending.push(self.nodes[child].first_child);
        }
        None
    }

    /// The slot of a field of a slot, made where no path named it yet.
    fn part(&mut self, node: Slot, field: u32) -> Slot {
        if let Some(child) = self.child(node, field) {
            return child;
        }
        let binder = self.nodes[node].binder;
        let child = self.node(binder, Some((node, field)));
        // The child is new: undoing its making takes back what it holds.
        self.nodes[child].next = self.nodes[node].first_child;
        self.touch(node);
        self.nodes[node].first_child = Some(child);
        child
    }

    /// The slot a path reaches from the slot of a binder.
    fn locate(&mut self, binder: u32, path: &[u32]) -> Slot {
        let mut node = self.slots[binder as usize];
        for &field in path {
            node = self.part(node, field);
        }
        node
    }

    /// Fills the slot of a binder at a path. The answer is the earlier
    /// use that forbids it: of the slot, or of a whole it is a part of,
    /// or, as the answer the caller keeps, of a part of it: the slots that
    /// meet, as the count states spending (`paths.rs`, `spends`), are those
    /// above and below in the tree.
    fn consume(&mut self, paths: &Paths, binder: u32, path: &[u32], place: Spot) -> Option<Spot> {
        let node = self.locate(binder, path);
        let mut whole = Some(node);
        while let Some(at) = whole {
            if let Some(first) = self.nodes[at].used {
                return Some(first);
            }
            whole = self.nodes[at].parent;
        }
        // A whole used after a part of it is refused, and is used all the
        // same: no path is then said to lack the parts left.
        let part = self.used_below(node);
        self.fill(node, Some(place), paths.event);
        if !paths.matches.is_empty() {
            self.filled(node);
        }
        part
    }

    /// Fills a slot, or empties it, now.
    fn fill(&mut self, node: Slot, used: Option<Spot>, event: u32) {
        let clock = self.tick();
        self.touch(node);
        let entry = &mut self.nodes[node];
        entry.used = used;
        entry.used_event = event;
        entry.used_at = clock;
    }

    /// Empties a slot, with no tick: what it was used at.
    fn empty(&mut self, node: Slot) -> Option<Spot> {
        self.touch(node);
        self.nodes[node].used.take()
    }

    /// The earliest use on the path of a node, of a whole it is a part of
    /// or of a part of it, with its time. O(the nodes above it and under
    /// it).
    // tidy(ends): the slots of a local, a tree: each slot is made once, with its parent,
    // and linked once among its parent's children (`part`)
    fn earliest_use(&self, node: Slot) -> Option<(Spot, u32)> {
        let mut earliest: Option<(Spot, u32)> = None;
        let mut keep = |entry: &Node| {
            if let Some(place) = entry.used
                && earliest.is_none_or(|(_, at)| entry.used_at < at)
            {
                earliest = Some((place, entry.used_at));
            }
        };
        let mut whole = Some(node);
        while let Some(at) = whole {
            keep(&self.nodes[at]);
            whole = self.nodes[at].parent;
        }
        let mut pending = vec![self.nodes[node].first_child];
        while let Some(at) = pending.pop() {
            let Some(child) = at else {
                continue;
            };
            keep(&self.nodes[child]);
            pending.push(self.nodes[child].next);
            pending.push(self.nodes[child].first_child);
        }
        earliest
    }

    /// Whether one node is the other or a part of it.
    fn within(&self, mut node: Slot, whole: Slot) -> bool {
        loop {
            if node == whole {
                return true;
            }
            match self.nodes[node].parent {
                Some(parent) => node = parent,
                None => return false,
            }
        }
    }

    /// The fields from a local to a node.
    fn path_of(&self, mut node: Slot) -> Vec<u32> {
        let mut path = Vec::new();
        while let Some(parent) = self.nodes[node].parent {
            path.push(self.nodes[node].field);
            node = parent;
        }
        path.reverse();
        path
    }
}

impl<'s> Analysis<'s> for Uses {
    fn left(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        blamed: &mut Spot,
        _events: &[Event],
        entered: Entered,
    ) -> Rule<()> {
        // A field read of a value with no name leaves the other fields
        // with nothing to reach them.
        if let Some(At::Project {
            whole,
            field,
            named: false,
            ..
        }) = entered.at
            && !paths.erased()
            && check.leaves_a_part(whole, field)?
        {
            check
                .count
                .faults_mut()
                .fault_at(*blamed, FaultKind::PartLeft, None, None);
        }
        Ok(())
    }

    fn bound(
        &mut self,
        _check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        let Event::Bind { inside, field, .. } = events[index] else {
            return Err(Wrong::malformed().into());
        };
        let opened = inside.and_then(|event| self.opened.get(&event).copied());
        let binder = paths.binders.len() as u32 - 1;
        self.bind(binder, opened.map(|whole| (whole, field)));
        Ok(())
    }

    fn used(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        using: &Using,
    ) -> Rule<()> {
        // What the checker computes counts nothing.
        let Some(base) = using.base else {
            return Ok(());
        };
        if paths.before_constant(using.binder) {
            return Ok(());
        }
        let (local, place, binder) = (using.local, using.place, using.binder);
        let (whole, depth) = {
            let binder = &paths.binders[binder as usize];
            (binder.held, binder.depth)
        };
        let held = match check.held_through(whole, &using.parts) {
            Err(Refusal::Stuck(_)) if paths.search => Held::Linear,
            held => held?,
        };
        let path: Vec<u32> = using.parts.iter().map(|part| part.0).collect();
        let fault = |check: &mut Counting<'_, 's>, kind, other| {
            check.count.faults_mut().push(Fault {
                kind,
                local: Some(local),
                path: path.clone(),
                place,
                other,
                stuck: None,
                type_: None,
                found: None,
            });
        };
        // A function closes over what is erased alone, and a key, which
        // is no variable of the program: it is compiled once for each
        // value of its keys (`language/syntax.md`, Lambdas). The function
        // of a join point is code of the one around it, and reads the rest
        // but a value used once, which it is given.
        if paths
            .closures
            .last()
            .is_some_and(|&closure| depth <= closure)
            && whole != Held::Ghost
            && !check.is_constant(local)
        {
            fault(check, FaultKind::Captured, None);
            return Ok(());
        }
        if depth < paths.functions.len() as u32 && matches!(whole, Held::Linear | Held::Tracked) {
            fault(check, FaultKind::JoinCaptured, None);
            return Ok(());
        }
        if matches!(check.machine.region()[local].origin(), Origin::Join { .. })
            && !matches!(base, At::Callee)
        {
            fault(check, FaultKind::JoinNotCalled, None);
            return Ok(());
        }
        let refused = match (base, held) {
            (At::Opened { event }, _) => {
                // Opening a record uses it as `opening_uses` says
                // (`paths.rs`); else its fields are used by their names.
                let Event::EnterSubject {
                    kind: SubjectKind::Opened { type_ },
                    ..
                } = events[event as usize]
                else {
                    return Err(Wrong::malformed().into());
                };
                let node = self.locate(binder, &path);
                self.opens(event, node);
                let length = self.opened_on_path.len();
                self.opened_on_path.push(node);
                self.changes.record(|| UsesUndo::OpenedOnPath(length));
                let opening_uses = match check.opening_uses(type_) {
                    Err(Refusal::Stuck(_)) if paths.search => true,
                    opening_uses => opening_uses?,
                };
                if !opening_uses {
                    return Ok(());
                }
                None
            }
            (At::Taken { event }, _) => {
                if fills(held) {
                    let node = self.locate(binder, &path);
                    self.takes(event, node);
                }
                None
            }
            (At::Callee, _) | (_, Held::Free) => None,
            (_, Held::Ghost) => Some(FaultKind::ErasedUsed),
            (At::Copied, Held::Linear) => Some(FaultKind::Copied),
            (At::Copied | At::Once { tracked: false }, Held::Tracked) => {
                Some(FaultKind::TokenWhereValueRuns)
            }
            _ => None,
        };
        if let Some(kind) = refused {
            fault(check, kind, None);
            // The use is refused once: it still fills the slot, so that
            // no path is then said to lack it.
            if fills(held) {
                self.consume(paths, binder, &path, place);
            }
        } else if fills(held)
            && let Some(first) = self.consume(paths, binder, &path, place)
        {
            fault(check, FaultKind::UsedTwice, Some(first));
        }
        Ok(())
    }

    /// A look (`looks.rs`): each token is held in the program, each is
    /// another, and none was used before the point where the look needs
    /// them in hand together: where it stands, for one that runs; where
    /// the last of them came in, for one where nothing runs. It fills no
    /// slot. O(the tokens squared, and the parts of each).
    fn looked(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        tokens: &[Option<Using>],
        runs: bool,
        place: Spot,
    ) -> Rule<()> {
        let mut nodes: Vec<(Slot, Local, Vec<u32>)> = Vec::with_capacity(tokens.len());
        let fault = |check: &mut Counting<'_, 's>, kind, local, path: &[u32], other| {
            check.count.faults_mut().push(Fault {
                kind,
                local,
                path: path.to_vec(),
                place,
                other,
                stuck: None,
                type_: None,
                found: None,
            });
        };
        for token in tokens {
            let Some(using) = token else {
                fault(check, FaultKind::LookedNotHeld, None, &[], None);
                continue;
            };
            let path: Vec<u32> = using.parts.iter().map(|part| part.0).collect();
            let held =
                check.held_through(paths.binders[using.binder as usize].held, &using.parts)?;
            if !held.once() {
                fault(
                    check,
                    FaultKind::LookedNotHeld,
                    Some(using.local),
                    &path,
                    None,
                );
                continue;
            }
            let node = self.locate(using.binder, &path);
            if nodes
                .iter()
                .any(|&(other, _, _)| self.within(node, other) || self.within(other, node))
            {
                fault(
                    check,
                    FaultKind::LookedTwice,
                    Some(using.local),
                    &path,
                    None,
                );
                continue;
            }
            nodes.push((node, using.local, path));
        }
        let point = if runs && paths.runs() {
            self.clock + 1
        } else {
            nodes
                .iter()
                .map(|&(node, _, _)| self.nodes[node].born)
                .max()
                .unwrap_or(0)
        };
        for (node, local, path) in nodes {
            if let Some((first, at)) = self.earliest_use(node)
                && at < point
            {
                fault(check, FaultKind::UsedTwice, Some(local), &path, Some(first));
            }
        }
        Ok(())
    }

    fn function_begins(&mut self, _paths: &Paths) {
        self.functions.push((self.bound.len(), self.scoped.len()));
        self.changes.record(|| UsesUndo::FunctionBegan);
    }

    fn function_ends(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        place: Spot,
    ) -> Rule<()> {
        let bound = self.function_closes()?;
        self.close(check, paths, bound, place)
    }

    fn branches_begin(&mut self, paths: &Paths, _events: &[Event], _index: usize) {
        self.branches.push(Branches {
            trail: self.trail.len(),
            binders: paths.binders.len(),
            bound: self.bound.len(),
            scoped: self.scoped.len(),
            touched: Vec::new(),
            first_end: None,
            given_back: None,
            opened: self.opened_on_path.len(),
            opened_by_branches: Vec::new(),
        });
        self.changes.record(|| UsesUndo::BranchesBegan);
    }

    fn branch_ends(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        _blamed: &mut Spot,
        place: Spot,
    ) -> Rule<()> {
        self.given_back_ends(check, paths, place)?;
        self.branch_ended(check, paths, place)
    }

    fn branches_end(&mut self, paths: &Paths, returning: u32) {
        let Some(branches) = self.branches.pop() else {
            return;
        };
        if returning > 0 {
            let length = self.opened_on_path.len();
            self.opened_on_path
                .extend_from_slice(&branches.opened_by_branches);
            self.changes.record(|| UsesUndo::OpenedOnPath(length));
        }
        let touched: &[(Slot, Counted)] = if returning == 0 {
            &[]
        } else {
            &branches.touched
        };
        // Each slot is kept whole before its first change (`fill`).
        for &(node, around) in touched {
            let entry = self.nodes[node];
            self.fill(node, entry.joined, entry.joined_event);
            let entry = &mut self.nodes[node];
            // The use stands where it was made, not where the `match`
            // ends: a binding of the branch after it comes in after it.
            entry.used_at = entry.joined_at;
            (
                entry.stamp,
                entry.agree,
                entry.joined,
                entry.joined_event,
                entry.joined_at,
            ) = around;
            if !paths.matches.is_empty() {
                self.filled(node);
            }
        }
        self.changes.record(|| UsesUndo::BranchesEnded(branches));
    }

    fn event(
        &mut self,
        _check: &mut Counting<'_, 's>,
        _paths: &Paths,
        _blamed: &mut Spot,
        events: &[Event],
        index: usize,
    ) -> Rule<()> {
        if let Event::GivenBack { subject } = events[index]
            && let Some(&node) = self.taken.get(&subject)
            && self.nodes[node].used.is_some()
        {
            self.branches.last().ok_or(Wrong::malformed())?;
            if let Some(used) = self.empty(node) {
                self.give_back(Some((node, used)))?;
            }
        }
        Ok(())
    }
}

impl Uses {
    /// The end of a default branch that was given the scrutinee back:
    /// the branch used it, as the other branches did by taking it apart,
    /// or it is a path that ends without using it. Either way the slot
    /// is filled after, as the `match` left it, and is no slot the
    /// branch filled on its own.
    fn given_back_ends<'s>(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        place: Spot,
    ) -> Rule<()> {
        let Some((node, first)) = self.give_back(None)? else {
            return Ok(());
        };
        let trail = self.branches.last().ok_or(Wrong::malformed())?.trail;
        if self.nodes[node].used.is_some() {
            if let Some(at) = self.trail[trail..]
                .iter()
                .rposition(|filled| *filled == node)
            {
                self.unfill(trail + at);
            }
            return Ok(());
        }
        self.fill(node, Some(first), u32::MAX);
        if !paths.never_returns() && self.used_below(node).is_none() {
            let binder = &paths.binders[self.nodes[node].binder as usize];
            check.count.faults_mut().push(Fault {
                kind: FaultKind::NeverUsed,
                local: Some(binder.local),
                path: self.path_of(node),
                place: binder.place,
                other: Some(place),
                stuck: None,
                type_: None,
                found: None,
            });
        }
        Ok(())
    }

    /// The end of a branch: the locals it bound are checked, and the
    /// slots it filled are counted for its `match` and emptied.
    fn branch_ended<'s>(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        place: Spot,
    ) -> Rule<()> {
        let (bound, trail, binders) = {
            let branches = self.branches.last().ok_or(Wrong::malformed())?;
            (
                (branches.bound, branches.scoped),
                branches.trail,
                branches.binders,
            )
        };
        let number = paths.matches.last().ok_or(Wrong::malformed())?.number;
        let returning = paths.reach.innermost().map_or(0, |reach| reach.returning());
        self.close(check, paths, bound, place)?;
        // A log whose branch began past what was filled is no log the
        // walk writes: refused, never a panic.
        if trail > self.trail.len() {
            return Err(Wrong::malformed().into());
        }
        let filled = self.split_filled(trail);
        let opened_from = self.branches.last().map_or(0, |branches| branches.opened);
        let opened = self
            .opened_on_path
            .split_off(opened_from.min(self.opened_on_path.len()));
        self.changes.record(|| UsesUndo::PutAside(opened.clone()));
        if !paths.never_returns()
            && let Some(innermost) = self.branches.last_mut()
        {
            let length = innermost.opened_by_branches.len();
            innermost.opened_by_branches.extend(opened);
            self.changes.record(|| UsesUndo::OpenedByBranches(length));
        }
        let filled = self.whole_by_fields(check, paths, filled, binders)?;
        let returns = !paths.never_returns();
        let first_end = self.branches.last().ok_or(Wrong::malformed())?.first_end;
        let mut agreed = 0;
        let mut lacking = Vec::new();
        for node in filled {
            if self.nodes[node].binder as usize >= binders {
                continue;
            }
            let entry = self.nodes[node];
            let (used, event) = (self.empty(node), entry.used_event);
            if !returns {
                continue;
            }
            agreed += 1;
            if entry.stamp == number {
                self.nodes[node].agree += 1;
            } else {
                self.touched(
                    node,
                    (
                        entry.stamp,
                        entry.agree,
                        entry.joined,
                        entry.joined_event,
                        entry.joined_at,
                    ),
                );
                let entry_at = entry.used_at;
                let entry = &mut self.nodes[node];
                entry.stamp = number;
                entry.agree = returning;
                entry.joined = used;
                entry.joined_event = event;
                entry.joined_at = entry_at;
                if returning > 1 {
                    lacking.push((node, first_end));
                }
            }
        }
        if returns {
            let touched = self
                .branches
                .last()
                .map_or(0, |branches| branches.touched.len());
            if agreed != touched {
                for at in 0..touched {
                    let node = self.branches.last().ok_or(Wrong::malformed())?.touched[at].0;
                    if self.nodes[node].agree != returning {
                        self.touch(node);
                        self.nodes[node].agree = returning;
                        lacking.push((node, Some(place)));
                    }
                }
            }
            if first_end.is_none() {
                self.first_end(place);
            }
        }
        for (node, other) in lacking {
            let entry = &self.nodes[node];
            let Some(used) = entry.joined else { continue };
            check.count.faults_mut().push(Fault {
                kind: FaultKind::BranchesDisagree,
                local: Some(paths.binders[entry.binder as usize].local),
                path: self.path_of(node),
                place: used,
                other,
                stuck: None,
                type_: None,
                found: None,
            });
        }
        Ok(())
    }

    /// The nodes a branch filled, where a local bound before its `match`
    /// was used by its fields, every field held once among them: the
    /// local, used whole, in place of those fields (`language/memory.md`,
    /// Records: branches agree path by path). So a branch that uses a
    /// record whole and one that uses it field by field agree. A local
    /// the branch filled whole, as a `match` inside it does where its own
    /// branches agree so, stands in place of the fields the branch filled
    /// besides, so the branch is counted at it alone. O(the nodes filled,
    /// and the fields of each such record).
    fn whole_by_fields<'s>(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        filled: Vec<Slot>,
        binders: usize,
    ) -> Rule<Vec<Slot>> {
        let mut roots: Vec<Slot> = Vec::new();
        for &node in &filled {
            let mut root = node;
            while let Some(parent) = self.nodes[root].parent {
                root = parent;
            }
            if root != node
                && (self.nodes[root].binder as usize) < binders
                && self.nodes[root].used.is_none()
                && !roots.contains(&root)
            {
                roots.push(root);
            }
        }
        // A local the branch used whole, as a `match` inside it may count
        // one used by its fields, holds what the branch used of its
        // fields before or after.
        let mut whole: Vec<Slot> = filled
            .iter()
            .copied()
            .filter(|&node| {
                let entry = &self.nodes[node];
                entry.parent.is_none()
                    && entry.first_child.is_some()
                    && (entry.binder as usize) < binders
                    && entry.used.is_some()
            })
            .collect();
        if roots.is_empty() && whole.is_empty() {
            return Ok(filled);
        }
        for root in roots {
            let binder = &paths.binders[self.nodes[root].binder as usize];
            let (local, held) = (binder.local, binder.held);
            let type_ = check.machine.region()[local].type_();
            // Where the class waits, the search's driver reads the local
            // as not used whole, and reads again once the unknown has
            // its value.
            let unused = match self.unused(check, root, type_, Value::local(local), held) {
                Err(Refusal::Stuck(unknown)) if paths.search => {
                    self.waited.get_or_insert(unknown);
                    Some(Vec::new())
                }
                unused => unused?,
            };
            if unused.is_none() {
                whole.push(root);
            }
        }
        let below = |uses: &Self, mut node: Slot, root: Slot| {
            while let Some(parent) = uses.nodes[node].parent {
                if parent == root {
                    return true;
                }
                node = parent;
            }
            false
        };
        let mut kept = Vec::with_capacity(filled.len());
        for node in filled {
            match whole.iter().find(|&&root| below(self, node, root)) {
                Some(&root) => {
                    let used = self.empty(node);
                    let event = self.nodes[node].used_event;
                    if self.nodes[root].used.is_none() {
                        self.fill(root, used, event);
                        kept.push(root);
                    }
                }
                None => kept.push(node),
            }
        }
        Ok(kept)
    }

    /// The end of a scope: each local bound since `bound` that is used
    /// once was used, unless control never reaches the end.
    fn close<'s>(
        &mut self,
        check: &mut Counting<'_, 's>,
        paths: &Paths,
        (bound, scoped): (usize, usize),
        end: Spot,
    ) -> Rule<()> {
        // A scope that began past the binders bound is no log the walk
        // writes: refused, never a panic.
        if bound > self.bound.len() || scoped > self.scoped.len() {
            return Err(Wrong::malformed().into());
        }
        let unscoped = self.scoped.split_off(scoped);
        self.changes.record(|| UsesUndo::Unscoped(unscoped));
        for binder in self.close_bound(bound) {
            let (local, held, place, ends) = {
                let binder = &paths.binders[binder as usize];
                (binder.local, binder.held, binder.place, binder.ends)
            };
            if (paths.never_returns() && !ends) || !held.once() {
                continue;
            }
            let node = self.slots[binder as usize];
            let type_ = check.machine.region()[local].type_();
            // What is never used is a fault alone, which the search's
            // driver does not keep: a class that waits there is passed.
            let unused = match self.unused(check, node, type_, Value::local(local), held) {
                Err(Refusal::Stuck(_)) if paths.search => continue,
                unused => unused?,
            };
            if let Some(path) = unused {
                check.count.faults_mut().push(Fault {
                    kind: FaultKind::NeverUsed,
                    local: Some(local),
                    path,
                    place,
                    other: Some(end),
                    stuck: None,
                    type_: None,
                    found: None,
                });
            }
        }
        Ok(())
    }

    /// The first part of a value held once that no use filled; none where
    /// it is used whole or by every field that is used once. O(1) for a
    /// value used whole, and the fields of a record used by its fields.
    fn unused<'s>(
        &self,
        check: &mut Counting<'_, 's>,
        node: Slot,
        type_: Value,
        value: Value,
        held: Held,
    ) -> Rule<Option<Vec<u32>>> {
        let entry = &self.nodes[node];
        if entry.used.is_some() {
            return Ok(None);
        }
        if entry.first_child.is_none() {
            return Ok(Some(Vec::new()));
        }
        let Some(mut record) = check.converting().record(type_)? else {
            return Ok(Some(Vec::new()));
        };
        for field in 0..record.fields() {
            let Some(telescope) = &mut record.telescope else {
                break;
            };
            let mark = check.converting().next_binder(telescope)?.mark;
            let field_type = check.converting().parameter(telescope)?;
            let projected = check.machine.project(check.writer, value, field)?;
            check.converting().give(telescope, projected)?;
            let field_held = check.converting().held(mark, field_type, held)?;
            if !field_held.once() {
                continue;
            }
            let part = match self.child(node, field) {
                None => Some(Vec::new()),
                Some(child) => check
                    .nested(|check| self.unused(check, child, field_type, projected, field_held))?,
            };
            if let Some(mut path) = part {
                path.insert(0, field);
                return Ok(Some(path));
            }
        }
        Ok(None)
    }
}

impl<'s> Counting<'_, 's> {
    /// Whether a record has a field used once other than one field.
    fn leaves_a_part(&mut self, whole: Value, read: u32) -> Rule<bool> {
        let Some(mut record) = self.converting().record(whole)? else {
            return Ok(false);
        };
        for field in 0..record.fields() {
            let Some(telescope) = &mut record.telescope else {
                break;
            };
            let mark = self.converting().next_binder(telescope)?.mark;
            let type_ = self.converting().parameter(telescope)?;
            let variable = self.machine.values().local(type_);
            self.converting().give(telescope, variable)?;
            if field != read && self.converting().held(mark, type_, Held::Linear)?.once() {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
