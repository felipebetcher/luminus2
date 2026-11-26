//! The explanation (`Engine.v`, "the explanation read", `met_conflict`,
//! `explaining_step`; `engine.md`, section 10).
//!
//! A definition that fails runs again, explaining: the same steps, taken
//! in one order, the earliest name first (`explaining_move`). What
//! changes:
//! - **Sources.** Each tell keeps where it comes from: the place of its
//!   run, a name of each thing its run read, and a mark where a decision
//!   it rests on was taken after a conflict (`Source`). Nothing copies
//!   another thing's sources: a list of them is a node of the store's
//!   table (`SourceTable`), a list prepended to or two lists joined, so
//!   a tell adds one node. A run that is not explaining keeps none: every
//!   handle is `Sources::NONE` and the table is empty.
//! - **A conflict of a block's own work is kept** (`met_conflict`): one
//!   met where the attempt is the block's group or its try is kept in
//!   that group's layer with what it met (`Conflict`), and a read of that
//!   class or fact waits for ever (`marked`). It rests on a conflict met
//!   before of what its run read, read from what it carried when met.
//! - **Read through the store.** Where a group's store is discarded, its
//!   conflicts are read through it (`resolved_here`): each name, a class
//!   or a fact, to the places of everything told of it, each once; the
//!   entries of one kind on one class or fact are one conflict. The block
//!   keeps what its discarded work met (`Store::explained`).
//!
//! A block's errors are its roots, the conflicts that rest on no other;
//! the world says each (`Runs::fault`), and the block is refused with the
//! least, by place then by what met.
//!
//! Time: running, a test of a flag where a conflict is met or a read
//! asks whether what it reads met one. Explaining, a tell adds a node; a
//! conflict met reads the conflicts around it, a find each; a read asks
//! the conflicts around its group, a find each; a discard reads each name
//! a conflict reaches once, each a walk of the equations of the view. The
//! one order reads the tasks that may step for the earliest name. Space:
//! running, none; explaining, a node for each tell, read and conflict.

use luminus_rules::engine::{Answer, Posed, Posing, Rules, ValueId};
use luminus_rules::{Place, Refusal, Runs};

use crate::engine::{At, Engine, Move, Target};
use crate::language::{Language, Shape};
use crate::reading::Reading;
use crate::store::{Facts, GroupIndex, Kind, Store};
use crate::tasks::Task;

/// What a run read: a value, read through its class, or a fact
/// (`Engine.v`, `subject`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Subject<V, F> {
    Value(V),
    Fact(F),
}

/// Where something comes from (`Engine.v`, `source`): the place of the
/// run that told it, what that run read, or a conflict a decision it
/// rests on was taken after. Which conflict that was nothing reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Source<V, F> {
    Run(Option<Place>),
    Read(Subject<V, F>),
    AfterConflict,
}

/// A list of sources: a node of a store's table, or none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Sources(u32);

impl Sources {
    pub(crate) const NONE: Sources = Sources(u32::MAX);
}

#[derive(Clone, Copy, Debug)]
enum Node<V, F> {
    /// A source before a list.
    Cons(Source<V, F>, Sources),
    /// Two lists, one after the other.
    Both(Sources, Sources),
}

/// The lists of sources of a store: nodes that only grow, so that a
/// handle names one list for ever and copies of a state share them.
#[derive(Clone, Debug)]
pub(crate) struct SourceTable<V, F> {
    nodes: Vec<Node<V, F>>,
}

impl<V: Copy, F: Copy> SourceTable<V, F> {
    pub(crate) fn new() -> Self {
        SourceTable { nodes: Vec::new() }
    }

    fn push(&mut self, node: Node<V, F>) -> Sources {
        let at = u32::try_from(self.nodes.len()).expect("fewer than 2^32 sources");
        self.nodes.push(node);
        Sources(at)
    }

    /// `source` before `rest`.
    pub(crate) fn cons(&mut self, source: Source<V, F>, rest: Sources) -> Sources {
        self.push(Node::Cons(source, rest))
    }

    /// `one` then `other`.
    pub(crate) fn both(&mut self, one: Sources, other: Sources) -> Sources {
        match (one, other) {
            (Sources::NONE, _) => other,
            (_, Sources::NONE) => one,
            _ => self.push(Node::Both(one, other)),
        }
    }

    /// The sources `from` holds, each node read once: a loop over a stack
    /// of the lists left.
    pub(crate) fn list(&self, from: Sources) -> Vec<Source<V, F>> {
        let mut found = Vec::new();
        let mut todo = vec![from];
        while let Some(at) = todo.pop() {
            if at == Sources::NONE {
                continue;
            }
            match self.nodes[at.0 as usize] {
                Node::Cons(source, rest) => {
                    found.push(source);
                    todo.push(rest);
                }
                Node::Both(one, other) => {
                    todo.push(other);
                    todo.push(one);
                }
            }
        }
        found
    }

    /// `sources`, a list held elsewhere, as a list of this table.
    pub(crate) fn listed(&mut self, sources: &[Source<V, F>]) -> Sources {
        sources
            .iter()
            .rev()
            .fold(Sources::NONE, |rest, source| self.cons(*source, rest))
    }
}

/// What a stuck task waited on (`Engine.v`, `target`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Waited<F, H> {
    Fact(F),
    Hole(H),
}

/// What a conflict met (`Engine.v`, `met`), with what the world is told
/// of it beside: the hole an equation or two decisions met at, the
/// refusal, the answer a check was given. No decision reads that.
#[derive(Clone, Debug)]
pub(crate) enum Met<V, F, H> {
    /// A fact's join refused.
    Clash(F),
    /// A class the language's equation refused, or two decisions.
    Unequal {
        hole: Option<H>,
        refused: Option<Refusal>,
    },
    /// A required answer, answered otherwise.
    Unmet {
        question: Posed,
        required: V,
        given: Result<V, Refusal>,
    },
    /// A class that holds a value that reaches it, by its least hole.
    Cycle(H),
    /// A group refused as stuck, with what its tasks waited on.
    Stuck(Vec<Waited<F, H>>),
    /// An action whose run found no answer, a choice's or one of the
    /// first stage, and its refusal.
    Unanswered { action: Posed, refused: Refusal },
    /// A block that answered the engine's refusal.
    GivenUp,
}

impl<V, F: PartialEq, H> Met<V, F, H> {
    /// Whether two conflicts of these kinds on one class or fact are one
    /// (`same_kind`).
    fn same_kind(&self, other: &Self) -> bool {
        match (self, other) {
            (Met::Clash(one), Met::Clash(other)) => one == other,
            (Met::Unequal { .. }, Met::Unequal { .. }) | (Met::Cycle(_), Met::Cycle(_)) => true,
            _ => false,
        }
    }

    /// The rank of the kind, for the order of a block's errors.
    fn rank(&self) -> u8 {
        match self {
            Met::Clash(_) => 0,
            Met::Unequal { .. } => 1,
            Met::Unmet { .. } => 2,
            Met::Cycle(_) => 3,
            Met::Stuck(_) => 4,
            Met::Unanswered { .. } => 5,
            Met::GivenUp => 6,
        }
    }
}

/// A conflict (`Engine.v`, `conflict`): what met, where it comes from,
/// and the class or fact it met, where it is kept on one.
#[derive(Clone, Debug)]
pub(crate) struct Conflict<V, F, H> {
    pub(crate) met: Met<V, F, H>,
    pub(crate) from: Sources,
    pub(crate) on: Option<Subject<V, F>>,
}

pub(crate) type SubjectOf<L> = Subject<<L as Language>::Value, <L as Language>::Fact>;
pub(crate) type SourceOf<L> = Source<<L as Language>::Value, <L as Language>::Fact>;
pub(crate) type MetOf<L> =
    Met<<L as Language>::Value, <L as Language>::Fact, <L as Language>::Hole>;
pub(crate) type ConflictOf<L> =
    Conflict<<L as Language>::Value, <L as Language>::Fact, <L as Language>::Hole>;

impl<L: Language> Store<L> {
    /// Whether a conflict met in `group` is kept: explaining, where the
    /// attempt it is in is the block's group or its try (`explained`).
    pub(crate) fn explained(&self, group: GroupIndex) -> bool {
        self.explaining
            && matches!(
                self.group(self.attempt_of(group)).kind,
                Kind::Block | Kind::Try
            )
    }

    /// The conflicts kept on `group`'s chain (`entries_around`).
    fn entries_around(&self, group: GroupIndex) -> impl Iterator<Item = &ConflictOf<L>> {
        self.group(group)
            .chain
            .iter()
            .flat_map(|level| self.layer(*level).met_here.iter())
    }

    /// Whether `one` and `other` name one fact, or one class of `group`'s
    /// view (`same_subject`).
    fn same_subject(&self, group: GroupIndex, one: SubjectOf<L>, other: SubjectOf<L>) -> bool {
        match (one, other) {
            (Subject::Fact(f), Subject::Fact(g)) => f == g,
            (Subject::Value(v), Subject::Value(w)) => self.same_class(group, v, w),
            _ => false,
        }
    }

    /// Whether `subject` met a conflict whose kind `kind` takes, in
    /// `group`'s view (`marked_as`). Running, none is kept.
    pub(crate) fn marked(
        &self,
        group: GroupIndex,
        subject: SubjectOf<L>,
        kind: impl Fn(&MetOf<L>) -> bool,
    ) -> bool {
        self.explaining
            && self.entries_around(group).any(|entry| {
                kind(&entry.met)
                    && entry
                        .on
                        .is_some_and(|on| self.same_subject(group, subject, on))
            })
    }

    /// Whether a class the equation refused holds `value` in `group`'s
    /// view: what it takes in, it meets no more (`absorbed`).
    pub(crate) fn absorbed(&self, group: GroupIndex, value: L::Value) -> bool {
        self.marked(group, Subject::Value(value), |met| {
            matches!(met, Met::Unequal { .. })
        })
    }

    /// A conflict met in `group` (`met_conflict`): running, or where it is
    /// not the block's own work, it fails the attempt `group` is in;
    /// explaining, it is kept there, resting on each conflict met before
    /// of what its run read.
    pub(crate) fn met_conflict(
        &mut self,
        group: GroupIndex,
        met: MetOf<L>,
        from: Sources,
        on: Option<SubjectOf<L>>,
    ) {
        if let Some(traced) = &mut self.traced {
            traced.push((
                group,
                Conflict {
                    met: met.clone(),
                    from,
                    on,
                },
            ));
        }
        if !self.explained(group) {
            // explaining, a choice's trial that fails keeps its cause, with
            // the hole the choice was for: once the trial ends its frame
            // holds it (`handed_up`), and a stuck read of that hole rests on
            // it (`refuse_stuck`); it refuses nothing itself (`failed_by`)
            let attempt = self.attempt_of(group);
            if self.explaining
                && let Some(hole) = self.group(attempt).for_hole
            {
                self.layer_mut(attempt)
                    .trials_given_up
                    .push((hole, Conflict { met, from, on }));
            }
            self.fail(group);
            return;
        }
        let rests = self.sources.list(from).into_iter().any(|source| {
            let Source::Read(read) = source else {
                return false;
            };
            !on.is_some_and(|on| self.same_subject(group, read, on))
                && self.entries_around(group).any(|entry| {
                    entry
                        .on
                        .is_some_and(|other| self.same_subject(group, read, other))
                })
        });
        let from = if rests {
            self.sources.cons(Source::AfterConflict, from)
        } else {
            from
        };
        let attempt = self.attempt_of(group);
        self.layer_mut(attempt)
            .met_here
            .push(Conflict { met, from, on });
    }

    /// A mark of the conflicts kept on `group`'s chain, where it holds
    /// one: what a decision taken after them rests on
    /// (`after_conflicts`).
    pub(crate) fn after_conflicts(&mut self, group: GroupIndex) -> Sources {
        if self.explaining && self.entries_around(group).next().is_some() {
            self.sources.cons(Source::AfterConflict, Sources::NONE)
        } else {
            Sources::NONE
        }
    }

    /// Where a conflict met in `group` because a run returned `answer`
    /// comes from (`passed_on`): `from`, and, where `answer` is the
    /// engine's refusal passed on, a mark of what the block met before,
    /// which made it.
    pub(crate) fn passed_on(
        &mut self,
        group: GroupIndex,
        from: Sources,
        answer: Answer,
    ) -> Sources {
        match answer {
            Err(Refusal::TakenBack(_)) => {
                let after = self.after_conflicts(group);
                self.sources.both(from, after)
            }
            _ => from,
        }
    }

    /// `source` before `rest`, explaining; running, none.
    pub(crate) fn kept(&mut self, source: SourceOf<L>, rest: Sources) -> Sources {
        if self.explaining {
            self.sources.cons(source, rest)
        } else {
            Sources::NONE
        }
    }

    /// `fact` clashed in `group`, told `from` (`clashed`): the conflict
    /// met, from what `group`'s layer held of it, what told it and a read
    /// of it. Where it is kept, the layer gives up what it held of the
    /// fact, which a read waits on for ever.
    pub(crate) fn clashed(&mut self, group: GroupIndex, fact: L::Fact, from: Sources) {
        let subject = Subject::Fact(fact);
        let sources = if self.explaining {
            let mine = self
                .layer(group)
                .told_by
                .get(&fact)
                .copied()
                .unwrap_or(Sources::NONE);
            let read = self.sources.cons(Source::Read(subject), Sources::NONE);
            let told = self.sources.both(from, read);
            self.sources.both(mine, told)
        } else {
            Sources::NONE
        };
        self.met_conflict(group, Met::Clash(fact), sources, Some(subject));
        if self.explained(group) {
            self.forget_fact(group, fact);
        }
    }

    /// What `x` was told by in `group`'s view (`subject_sources`): a
    /// fact's sources through the layers of its chain from Root in, or
    /// every equation of a class's.
    fn subject_sources(
        &self,
        language: &L,
        root: &Facts<L>,
        group: GroupIndex,
        subject: SubjectOf<L>,
    ) -> Vec<SourceOf<L>> {
        match subject {
            Subject::Fact(fact) => {
                let mut held = root.get(&fact).copied();
                // Root holds values alone: where a block's work told them
                // ended with the block
                let mut found: Vec<SourceOf<L>> = Vec::new();
                for level in self.group(group).chain.iter() {
                    let layer = self.layer(*level);
                    let Some(value) = layer.facts.get(&fact) else {
                        continue;
                    };
                    let mine = layer
                        .told_by
                        .get(&fact)
                        .map_or_else(Vec::new, |from| self.sources.list(*from));
                    match held.and_then(|earlier| language.fact_join(fact, earlier, *value)) {
                        Some(joined) => {
                            held = Some(joined);
                            found.extend(mine);
                        }
                        None if held.is_none() => {
                            held = Some(*value);
                            found.extend(mine);
                        }
                        None => {
                            held = Some(*value);
                            found = mine;
                        }
                    }
                }
                found
            }
            Subject::Value(value) => {
                let mut found = Vec::new();
                for level in self.group(group).chain.iter() {
                    for equality in &self.layer(*level).equations {
                        if self.same_class(group, equality.one, value) {
                            found.extend(self.sources.list(equality.because));
                        }
                    }
                }
                found
            }
        }
    }

    /// The places `start` and the names `from` holds come to, read
    /// through `group`'s view, each class or fact once, with the sources
    /// of `from` that are no name (`read_sources`).
    fn read_sources(
        &self,
        language: &L,
        root: &Facts<L>,
        group: GroupIndex,
        start: Option<SubjectOf<L>>,
        from: &[SourceOf<L>],
    ) -> Vec<SourceOf<L>> {
        let mut found: Vec<SourceOf<L>> = from
            .iter()
            .copied()
            .filter(|source| !matches!(source, Source::Read(_)))
            .collect();
        let mut todo: Vec<SubjectOf<L>> = start.into_iter().collect();
        todo.extend(from.iter().filter_map(|source| match source {
            Source::Read(subject) => Some(*subject),
            _ => None,
        }));
        let mut seen: Vec<SubjectOf<L>> = Vec::new();
        let mut next = 0;
        while next < todo.len() {
            let subject = todo[next];
            next += 1;
            if seen
                .iter()
                .any(|done| self.same_subject(group, subject, *done))
            {
                continue;
            }
            seen.push(subject);
            for source in self.subject_sources(language, root, group, subject) {
                match source {
                    Source::Run(_) => found.push(source),
                    Source::Read(read) => todo.push(read),
                    Source::AfterConflict => {}
                }
            }
        }
        found
    }

    /// The conflicts `group` keeps, read through its store
    /// (`resolved_here`): the entries of one kind on one class or fact
    /// one conflict, which rests on another only where each of them does;
    /// each with the places of what it read. What is left is no name:
    /// each conflict's sources are its places, and a mark where it rests.
    pub(crate) fn resolved_here(
        &mut self,
        language: &L,
        root: &Facts<L>,
        group: GroupIndex,
    ) -> Vec<ConflictOf<L>> {
        struct Merged<C> {
            conflict: C,
            from: Vec<Sources>,
            rests: bool,
        }
        let mut merged: Vec<Merged<ConflictOf<L>>> = Vec::new();
        for entry in self.layer(group).met_here.iter().rev() {
            let rests = self
                .sources
                .list(entry.from)
                .contains(&Source::AfterConflict);
            let one = merged.iter_mut().find(|kept| {
                kept.conflict.met.same_kind(&entry.met)
                    && match (kept.conflict.on, entry.on) {
                        (Some(one), Some(other)) => self.same_subject(group, one, other),
                        _ => false,
                    }
            });
            match one {
                Some(kept) => {
                    kept.from.push(entry.from);
                    kept.rests &= rests;
                }
                None => merged.push(Merged {
                    conflict: entry.clone(),
                    from: vec![entry.from],
                    rests,
                }),
            }
        }
        let mut resolved = Vec::new();
        for kept in merged {
            let from: Vec<SourceOf<L>> = kept
                .from
                .iter()
                .flat_map(|from| self.sources.list(*from))
                .filter(|source| kept.rests || *source != Source::AfterConflict)
                .collect();
            let read = self.read_sources(language, root, group, kept.conflict.on, &from);
            let from = self.sources.listed(&read);
            resolved.push(Conflict {
                from,
                ..kept.conflict
            });
        }
        resolved
    }

    /// Whether a conflict rests on another (`rests_on_a_conflict`).
    pub(crate) fn rests(&self, conflict: &ConflictOf<L>) -> bool {
        self.sources
            .list(conflict.from)
            .contains(&Source::AfterConflict)
    }

    /// The places a conflict comes from (`places_of`).
    pub(crate) fn places(&self, conflict: &ConflictOf<L>) -> Vec<Option<Place>> {
        self.sources
            .list(conflict.from)
            .into_iter()
            .filter_map(|source| match source {
                Source::Run(place) => Some(place),
                _ => None,
            })
            .collect()
    }
}

/// A root of a block's explanation: what met, and the places it comes
/// from.
struct Root<L: Language> {
    met: MetOf<L>,
    places: Vec<Option<Place>>,
}

/// The least of the places a conflict comes from, a run of no place after
/// every place (`first_place`).
fn first_place(places: &[Option<Place>]) -> Option<Place> {
    places.iter().flatten().min().copied()
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Engine<'w, W, R> {
    /// Whether `target` met a conflict in `at`'s view (`conflicting_in`):
    /// a read of it waits for ever.
    pub(crate) fn conflicting_in(&self, at: At, target: Target) -> bool {
        let subject = match target {
            Target::Fact(fact) => Subject::Fact(fact),
            Target::Hole(hole) => Subject::Value(self.reading.hole_value(hole)),
        };
        self.store(at.block).marked(at.group, subject, |_| true)
    }

    /// What a tell of the task at `id` carries: its run's place and what
    /// its run read (`sources_of`).
    pub(crate) fn sources_of(&mut self, id: u32) -> Sources {
        if !self.explaining {
            return Sources::NONE;
        }
        let task = self.task(id);
        let (block, depends) = (task.group.block, task.depends);
        let place = self.run_place(task);
        self.state.blocks[block as usize]
            .store
            .kept(Source::Run(place), depends)
    }

    /// What a tell of `task`, taken from the state, carries.
    pub(crate) fn sources_of_task(&mut self, task: &Task) -> Sources {
        if !self.explaining {
            return Sources::NONE;
        }
        let place = self.run_place(task);
        self.state.blocks[task.group.block as usize]
            .store
            .kept(Source::Run(place), task.depends)
    }

    /// The block whose group is `at` answers `answer`, which its run told
    /// from `from` (`given_up`). The engine's refusal, explained, is a
    /// conflict of the block's own, resting on what it met before:
    /// whatever made the refusal and whoever passed it on.
    pub(crate) fn given_up(&mut self, at: At, from: Sources, answer: Answer) {
        let store = &mut self.state.blocks[at.block as usize].store;
        if !matches!(answer, Err(Refusal::TakenBack(_))) || !store.explained(at.group) {
            return;
        }
        let from = store.passed_on(at.group, from, answer);
        store.met_conflict(at.group, Met::GivenUp, from, None);
    }

    /// The task at `id` read `subject`: what its run read
    /// (`reading`).
    pub(crate) fn read_by(&mut self, id: u32, subject: SubjectOf<crate::engine::Words<'w, W, R>>) {
        let task = self.task(id);
        let (block, depends) = (task.group.block, task.depends);
        let depends = self.state.blocks[block as usize]
            .store
            .kept(Source::Read(subject), depends);
        self.task_mut(id).depends = depends;
    }

    /// The task at `id` goes on after a decision taken after the conflicts
    /// on `at`'s chain (`reading` of `after_conflicts`).
    pub(crate) fn read_after_conflicts(&mut self, id: u32, at: At) {
        let depends = self.task(id).depends;
        let store = &mut self.state.blocks[at.block as usize].store;
        let after = store.after_conflicts(at.group);
        let depends = store.sources.both(after, depends);
        self.task_mut(id).depends = depends;
    }

    /// A conflict met in `at` (`met_conflict`).
    pub(crate) fn met_conflict(
        &mut self,
        at: At,
        met: MetOf<crate::engine::Words<'w, W, R>>,
        from: Sources,
        on: Option<SubjectOf<crate::engine::Words<'w, W, R>>>,
    ) {
        self.state.blocks[at.block as usize]
            .store
            .met_conflict(at.group, met, from, on);
    }

    /// The conflicts kept in `at` and the groups inside it, read through
    /// the store before it is discarded (`cleared`).
    pub(crate) fn read_before_clearing(
        &mut self,
        at: At,
    ) -> Vec<ConflictOf<crate::engine::Words<'w, W, R>>> {
        if !self.explaining {
            return Vec::new();
        }
        let inside = self.store(at.block).subtree(at.group);
        let mut read = Vec::new();
        for group in inside {
            if self.store(at.block).layer(group).met_here.is_empty() {
                continue;
            }
            let block = &mut self.state.blocks[at.block as usize];
            read.extend(
                block
                    .store
                    .resolved_here(&self.reading, &self.state.root, group),
            );
        }
        read
    }

    /// The conflicts read through a cleared group's store, kept in the
    /// group around, on no class or fact; a block's group gives them to
    /// its block (`cleared`).
    pub(crate) fn keep_read(
        &mut self,
        at: At,
        up: Option<GroupIndex>,
        read: Vec<ConflictOf<crate::engine::Words<'w, W, R>>>,
    ) {
        let store = &mut self.state.blocks[at.block as usize].store;
        match up {
            Some(up) => store
                .layer_mut(up)
                .met_here
                .extend(read.into_iter().map(|conflict| Conflict {
                    on: None,
                    ..conflict
                })),
            None => store.explained.extend(read),
        }
    }

    /// The explanation's one step: the task of the earliest name that
    /// can step, else the decision of the earliest group that has one
    /// (`explaining_step`). Each task found unable is kept in the index of
    /// what it waits on.
    ///
    /// The tasks found able are kept in the order of their names
    /// (`able`), and only those made ready since are read: a step enabled
    /// stays enabled as the state grows (`rises_`), so a task found able
    /// is read again only when it comes first, where a conflict kept since
    /// or a group failed may have stopped it. A task whose name moved since
    /// it was found is there again under its new name, from `ready`.
    ///
    /// Time: each task made ready, one read of its step and O(log n) names
    /// compared, n the tasks able; and each task the step finds no longer
    /// able, one read.
    pub(crate) fn explaining_move(&mut self) -> Option<Move> {
        let ready = std::mem::take(&mut self.state.ready);
        for id in ready {
            if self.state.tasks[id as usize].is_none() {
                continue;
            }
            if self.plan(id).is_some() {
                self.found_able(id);
            } else {
                self.wait(id);
            }
        }
        while let Some((name, id)) = self.state.able.pop() {
            let Some(task) = &self.state.tasks[id as usize] else {
                continue;
            };
            if task.name != name {
                continue;
            }
            if self.plan(id).is_some() {
                return Some(Move::Task(id));
            }
            self.wait(id);
        }
        self.decisions()
            .into_iter()
            .min_by(|(a, _), (b, _)| self.name_order(&self.work(*a).gid, &self.work(*b).gid))
            .map(|(at, decision)| Move::Group(at, decision))
    }

    /// The task at `id`, able to step, kept among the tasks able at its
    /// place by its name, the latest first; once.
    fn found_able(&mut self, id: u32) {
        let name = &self.task(id).name;
        let at = self
            .state
            .able
            .partition_point(|(other, _)| self.name_order(other, name).is_gt());
        if self
            .state
            .able
            .get(at)
            .is_some_and(|(other, held)| *held == id && other == name)
        {
            return;
        }
        let name = name.clone();
        self.state.able.insert(at, (name, id));
    }

    /// Whether a block was refused by the engine: its definition fails,
    /// and the run is explained.
    pub(crate) fn any_taken_back(&self) -> bool {
        self.state
            .blocks
            .iter()
            .any(|block| matches!(block.verdict, Some(Err(Refusal::TakenBack(_)))))
    }

    /// The roots of `block`'s explanation (`explanation_of`, `is_root`):
    /// what its discarded work met, and what its groups hold, read through
    /// its store; each with its places.
    fn roots(&mut self, block: u32) -> Vec<Root<crate::engine::Words<'w, W, R>>> {
        let mut conflicts = self.state.blocks[block as usize].store.explained.clone();
        let groups: Vec<GroupIndex> = self.store(block).groups().collect();
        for group in groups {
            let held = &mut self.state.blocks[block as usize];
            conflicts.extend(
                held.store
                    .resolved_here(&self.reading, &self.state.root, group),
            );
        }
        let store = &self.state.blocks[block as usize].store;
        conflicts
            .into_iter()
            .filter(|conflict| !store.rests(conflict))
            .map(|conflict| Root {
                places: store.places(&conflict),
                met: conflict.met,
            })
            .collect()
    }

    /// Each refused block's roots said by the world, the block refused
    /// with the least: by place, a run of no place after every place,
    /// then by what met (`Runs::fault`).
    pub(crate) fn report_roots(&mut self) {
        for block in 0..self.state.blocks.len() {
            let block = u32::try_from(block).expect("fewer than 2^32 blocks");
            let mut roots = self.roots(block);
            roots.sort_by(|one, other| {
                let (p, q) = (first_place(&one.places), first_place(&other.places));
                let by_place = match (p, q) {
                    (Some(p), Some(q)) => p.cmp(&q),
                    (Some(_), None) => std::cmp::Ordering::Less,
                    (None, Some(_)) => std::cmp::Ordering::Greater,
                    (None, None) => std::cmp::Ordering::Equal,
                };
                by_place.then(one.met.rank().cmp(&other.met.rank()))
            });
            let errors: Vec<Refusal> = roots
                .iter()
                .map(|root| self.said(&root.met, &root.places))
                .collect();
            if self.trace.is_some() {
                for (root, said) in roots.iter().zip(&errors) {
                    self.trace_root(block, &root.met, &root.places, *said);
                }
            }
            self.state.blocks[block as usize].errors = errors;
        }
    }

    /// What the world says of a root (`Runs::fault`).
    fn said(
        &self,
        met: &MetOf<crate::engine::Words<'w, W, R>>,
        places: &[Option<Place>],
    ) -> Refusal {
        let mut places: Vec<Place> = places.iter().flatten().copied().collect();
        places.sort_unstable();
        places.dedup();
        let described = |hole| self.reading.holes.description(hole);
        let waited: Vec<luminus_rules::Waited> = match met {
            Met::Stuck(waited) => waited
                .iter()
                .map(|target| match target {
                    Waited::Fact(fact) => luminus_rules::Waited::Fact(*fact),
                    Waited::Hole(hole) => luminus_rules::Waited::Hole(described(*hole)),
                })
                .collect(),
            _ => Vec::new(),
        };
        let met = match met {
            Met::Clash(fact) => luminus_rules::Met::Clash(*fact),
            Met::Unequal { hole, refused } => luminus_rules::Met::Unequal {
                hole: hole.map(described),
                refused: *refused,
            },
            Met::Unmet {
                question,
                required,
                given,
            } => {
                // Answers of the question, handed back as its answer's kind.
                let Some(Posing::Question { answer, .. }) = self.posing(*question) else {
                    unreachable!("what is required is a question")
                };
                let answered = |value| Reading::<W, R>::erased(answer, value);
                luminus_rules::Met::Unmet {
                    question: *question,
                    required: answered(*required),
                    given: given.map(answered),
                }
            }
            Met::Cycle(hole) => luminus_rules::Met::Cycle(Some(described(*hole))),
            Met::Stuck(_) => luminus_rules::Met::Stuck(&waited),
            Met::Unanswered { action, refused } => luminus_rules::Met::Unanswered {
                action: *action,
                refused: *refused,
            },
            Met::GivenUp => luminus_rules::Met::GivenUp,
        };
        self.reading.world.fault(luminus_rules::Conflict {
            met,
            places: &places,
        })
    }

    /// The hole a value is, where it is one.
    pub(crate) fn hole_of(&self, value: ValueId) -> Option<luminus_rules::Hole> {
        match self.reading.shape(value, &mut Vec::new()) {
            Shape::Hole(hole) => Some(hole),
            _ => None,
        }
    }
}

impl<L: Language> Store<L> {
    /// `fact` taken from `group`'s layer: what it held of it, and where
    /// that came from.
    fn forget_fact(&mut self, group: GroupIndex, fact: L::Fact) {
        let layer = self.layer_mut(group);
        layer.facts.remove(&fact);
        layer.told_by.remove(&fact);
        if let Some(holders) = self.holders_mut(fact) {
            holders.retain(|g| *g != group);
        }
    }
}
