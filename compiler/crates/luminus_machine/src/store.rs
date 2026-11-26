//! The store of a block: its groups, each with a layer of what was told
//! in it, and the view of each group, the layers of its chain from the
//! block's group in (`Engine.v`, "groups", "facts" and "the holes").
//!
//! A block's store is its own: no view reads another block's store, and a
//! block reads another only through the facts Root holds once that block
//! has left, which reach a view as `Facts` given to the read. So blocks run
//! apart, one store each.
//!
//! **Layers.** A layer holds the equations told in it, a set read by its
//! closure (`own`, the closure of the layer alone, which `equate` reads
//! where the view joins two values already), the decisions among them,
//! each fact's join, the holes made in it and those a group kept into it
//! made (`kept_makers`), the pairs met in it (`equated`), and the holes a
//! rule read by head in it.
//!
//! **Views as chains.** The view of a group is the closure of the layers
//! of its chain. Each group keeps a forest (`view`) over the roots of the
//! view around it: a value of its forest is a class of the view around,
//! and a link is a merge the group's own layer made, so the group's view
//! is the view around refined. A find reads the forests of the chain from
//! the block's group in, each at the root the one around gave, and stops
//! at the first that holds none of the class: a group holds an entry for
//! a class only where the group around holds one for it (`ensure_entry`),
//! so no group further in can. Each root keeps the summary of its class in
//! that view (`Summary`) and the groups just inside that hold an entry on
//! it (`inside`): what a merge must take to them. A merge of two classes
//! of a view merges them in every group inside that holds an entry on
//! either (`join_view`), from the outside in, and in no other: a group that
//! holds none sees the merge through the view around.
//!
//! No walk goes down the parts of a leaf (`Shape::Leaf`): no hole and no
//! cycle lie there, so a walk costs what the values written hold, not
//! the numbers they name.
//!
//! Time: a find, one lookup per group of the chain that holds the class,
//! each O(log n) of its forest; a merge, its finds and one summary merge in
//! the group and in each group inside holding an entry on either class; a
//! read of a settled value, one find for each class read through; the
//! members of a class, its members at each group of the chain that holds
//! it; whether a step's merges made a cycle, the classes reached from what
//! they merged; a view's cycle or a group's script, from what was merged
//! or told since it was last read. Space: one entry per value a layer
//! names, and one per class and group that holds an entry on it; for each
//! group, two per union it made, and the sides its script has left.

use luminus_structures::{Map, Set};

use crate::classes::{Forest, Summary};
use crate::explanation::{ConflictOf, SourceTable, Sources};
use crate::language::{Language, Shape};

/// A group of the block's store, by its place in the store.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct GroupIndex(pub(crate) u32);

impl GroupIndex {
    fn at(self) -> usize {
        self.0 as usize
    }
}

/// What a group is (`Engine.v`, `kind`), as far as the store reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    /// A block's work, under Root.
    Block,
    /// A block's try: its facts are told here.
    Try,
    /// An attempt.
    Frame,
    /// The trial of a choice: seen through, and nothing of its frame is
    /// made while it is open.
    Trial,
    /// A question run until its answer stops moving: seen through, and no
    /// conflict fails it.
    Round,
}

/// Two values one, a hole being a value, in no order; `by_rule` where it
/// is a decided hole's decision; and where it comes from, explaining.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Equality<V> {
    pub(crate) one: V,
    pub(crate) other: V,
    pub(crate) by_rule: bool,
    pub(crate) because: Sources,
}

/// What a layer decided of a hole: one value, or two that disagree.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Decision<V> {
    One(V),
    Disagree,
}

/// Each fact a layer held, with its value and where it came from.
pub(crate) type FactsTold<L> = Vec<(<L as Language>::Fact, <L as Language>::Value, Sources)>;

/// The facts a view reads beside its layers: Root's.
pub(crate) type Facts<L> = Map<<L as Language>::Fact, <L as Language>::Value>;

/// What a group's layer holds.
pub(crate) struct Layer<L: Language> {
    pub(crate) equations: Vec<Equality<L::Value>>,
    /// The closure of `equations` alone.
    pub(crate) own: Forest<L::Value, Summary<L>>,
    pub(crate) decisions: Map<L::Hole, Decision<L::Value>>,
    /// Each fact's join of what was told of it here.
    pub(crate) facts: Map<L::Fact, L::Value>,
    pub(crate) made: Set<L::Hole>,
    pub(crate) kept_makers: Set<L::Hole>,
    /// The pairs met here, each in the order by structure.
    pub(crate) equated: Set<(L::Value, L::Value)>,
    /// Explaining: where each fact's join comes from.
    pub(crate) told_by: Map<L::Fact, Sources>,
    /// Explaining: the conflicts of the block's own work met here, each
    /// with what it met (`Engine.v`, `met_here`).
    pub(crate) met_here: Vec<ConflictOf<L>>,
    /// Explaining: the cause of each choice's trial given up inside
    /// this group, with the hole the choice was for; a stuck read of that
    /// hole rests on it (`Engine.v`, `trials_given_up`).
    pub(crate) trials_given_up: Vec<(L::Hole, ConflictOf<L>)>,
}

impl<L: Language> Clone for Layer<L> {
    fn clone(&self) -> Self {
        Layer {
            equations: self.equations.clone(),
            own: self.own.clone(),
            decisions: self.decisions.clone(),
            facts: self.facts.clone(),
            made: self.made.clone(),
            kept_makers: self.kept_makers.clone(),
            equated: self.equated.clone(),
            told_by: self.told_by.clone(),
            met_here: self.met_here.clone(),
            trials_given_up: self.trials_given_up.clone(),
        }
    }
}

impl<L: Language> Layer<L> {
    fn new() -> Self {
        Layer {
            equations: Vec::new(),
            own: Forest::new(),
            decisions: Map::new(),
            facts: Map::new(),
            made: Set::new(),
            kept_makers: Set::new(),
            equated: Set::new(),
            told_by: Map::new(),
            met_here: Vec::new(),
            trials_given_up: Vec::new(),
        }
    }
}

/// What a root of a view keeps: its class's summary, and the groups just
/// inside that hold an entry on it.
pub(crate) struct ViewRoot<L: Language> {
    pub(crate) summary: Summary<L>,
    pub(crate) inside: Vec<GroupIndex>,
}

impl<L: Language> Clone for ViewRoot<L> {
    fn clone(&self) -> Self {
        ViewRoot {
            summary: self.summary,
            inside: self.inside.clone(),
        }
    }
}

pub(crate) struct Group<L: Language> {
    /// The group around; none for the block's group, under Root.
    pub(crate) up: Option<GroupIndex>,
    pub(crate) kind: Kind,
    /// Of a choice's trial, the hole its cause is for where it is given
    /// up: the hole the choice names, but for a choice held to the end
    /// (`Engine.v`, `cause_hole`).
    pub(crate) for_hole: Option<L::Hole>,
    /// The groups around it and itself, the block's group first.
    pub(crate) chain: Box<[GroupIndex]>,
    /// It met a conflict: nothing in it steps but its own end.
    pub(crate) failed: bool,
    /// The groups just inside it.
    pub(crate) children: Vec<GroupIndex>,
    pub(crate) layer: Layer<L>,
    /// The view around refined by this group's layer.
    view: Forest<L::Value, ViewRoot<L>>,
    /// The roots of the classes this group's view made one, two for each
    /// union, since the view was built: what the end of a step reads of
    /// the cycles of the views from here in (`least_cyclic`).
    merged: Vec<L::Value>,
    /// What the end of a step has read of the cycles of this view; none
    /// where it has read nothing since the view was built.
    cycles: Option<Cycles<L::Value>>,
    /// What a census has read of the group's script since its view was
    /// built (`script_holes`).
    script: std::cell::RefCell<Script<L>>,
}

/// The sides of a group's equations its script may wait on, as a census
/// last read them (`Store::script_holes`): the equations of its layer
/// read, the store's count of groups moved or cleared then, and each
/// hole on a side of an equation the view around did not hold one,
/// whose class there held no value, split by whether it was made inside
/// the group.
struct Script<L: Language> {
    read: u32,
    moved: u64,
    open: Vec<ScriptSide<L>>,
    made: Vec<ScriptSide<L>>,
}

impl<L: Language> Default for Script<L> {
    fn default() -> Self {
        Script {
            read: 0,
            moved: 0,
            open: Vec::new(),
            made: Vec::new(),
        }
    }
}

impl<L: Language> Clone for Script<L> {
    fn clone(&self) -> Self {
        Script {
            read: self.read,
            moved: self.moved,
            open: self.open.clone(),
            made: self.made.clone(),
        }
    }
}

/// A hole on a side of an equation of a group's layer, with the equation.
struct ScriptSide<L: Language> {
    one: L::Value,
    other: L::Value,
    side: L::Value,
    hole: L::Hole,
}

impl<L: Language> Clone for ScriptSide<L> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<L: Language> Copy for ScriptSide<L> {}

/// The cycles of a view read so far (`Store::least_cyclic`): for each
/// group of the chain, how much of its `merged` was read, and the least
/// side of the view's equations found on a cycle.
#[derive(Clone)]
struct Cycles<V> {
    read: Vec<u32>,
    least: Option<V>,
}

impl<L: Language> Clone for Group<L> {
    fn clone(&self) -> Self {
        Group {
            up: self.up,
            kind: self.kind,
            for_hole: self.for_hole,
            chain: self.chain.clone(),
            failed: self.failed,
            children: self.children.clone(),
            layer: self.layer.clone(),
            view: self.view.clone(),
            merged: self.merged.clone(),
            cycles: self.cycles.clone(),
            script: self.script.clone(),
        }
    }
}

/// A run of the language's equation of two values, posted in a group
/// whose own layer had not met them (`Engine.v`, `equation_task`): the two
/// in the order by structure, and the hole two makers beside each other
/// met at, where the tell was that meeting.
pub(crate) struct EquationTask<L: Language> {
    pub(crate) group: GroupIndex,
    pub(crate) one: L::Value,
    pub(crate) other: L::Value,
    pub(crate) about: Option<L::Hole>,
}

impl<L: Language> Clone for EquationTask<L> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<L: Language> Copy for EquationTask<L> {}

/// What changed in the store that a task waiting on it reads
/// (`Engine.v`, `waits_on`): the engine wakes the tasks that wait on it
/// and no others (`waits_on_is_enough`).
pub(crate) enum Change<L: Language> {
    /// Two classes made one in a group's view: the group, and each root
    /// before the merge.
    Class(GroupIndex, L::Value),
    /// A hole made in a group.
    Made(L::Hole),
    /// A decided hole decided in a layer.
    Decided(L::Hole),
    /// A fact told in a layer.
    Fact(L::Fact),
}

impl<L: Language> Clone for Change<L> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<L: Language> Copy for Change<L> {}

/// What the store did, counted where it is done; no step reads it.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct Work {
    /// Equations a tell met: its own, and one for each pair of parts taken
    /// apart.
    pub(crate) equates: u64,
    /// Finds in a view.
    pub(crate) finds: u64,
    /// Two classes of a view made one, in the group told.
    pub(crate) unions: u64,
    /// Two classes met through their canonical members (`meet`).
    pub(crate) meetings: u64,
    /// Two values of one head taken apart.
    pub(crate) taken_apart: u64,
    /// Runs of the language's equation posted.
    pub(crate) equation_tasks: u64,
    /// Holes made as parts of an imitation.
    pub(crate) part_holes: u64,
}

/// The store of one block.
pub(crate) struct Store<L: Language> {
    /// Each group by its index; none for a group cleared.
    groups: Vec<Option<Group<L>>>,
    /// The groups that made each hole.
    makers: Map<L::Hole, Vec<GroupIndex>>,
    /// The groups whose own layer decided each hole.
    deciders: Map<L::Hole, Vec<GroupIndex>>,
    /// The groups whose own layer holds each fact.
    holders: Map<L::Fact, Vec<GroupIndex>>,
    /// How many times a group was moved or cleared: what may leave a hole
    /// no longer made inside a group (`script_holes`).
    moved: u64,
    /// The equations posted and not yet taken by a task.
    pub(crate) tasks: Vec<EquationTask<L>>,
    /// What changed since the engine last read it.
    pub(crate) changes: Vec<Change<L>>,
    /// Where debug assertions are on, the pairs of two keys the store met
    /// as unequal without the language's equation, which the engine holds
    /// to the law that the equation refuses them at once
    /// (`checks.rs`, `check_refused_at_once`).
    pub(crate) refused_at_once: Vec<(GroupIndex, L::Value, L::Value)>,
    pub(crate) work: Work,
    /// Whether the run explains: a conflict of the block's own work is
    /// kept, and what is told keeps where it comes from.
    pub(crate) explaining: bool,
    /// Explaining, the lists of sources of what the block tells.
    pub(crate) sources: SourceTable<L::Value, L::Fact>,
    /// Explaining, the conflicts the block's discarded work met, read
    /// through its store (`Engine.v`, `InWork`).
    pub(crate) explained: Vec<ConflictOf<L>>,
    /// Where the run is traced, each conflict met since the engine last
    /// wrote them, with the group it was met in (`trace.rs`); none where it
    /// is not. Nothing reads it but the trace.
    pub(crate) traced: Option<Vec<(GroupIndex, ConflictOf<L>)>>,
}

impl<L: Language> Clone for Store<L> {
    fn clone(&self) -> Self {
        Store {
            explaining: self.explaining,
            sources: self.sources.clone(),
            explained: self.explained.clone(),
            groups: self.groups.clone(),
            makers: self.makers.clone(),
            deciders: self.deciders.clone(),
            holders: self.holders.clone(),
            moved: self.moved,
            tasks: self.tasks.clone(),
            refused_at_once: self.refused_at_once.clone(),
            changes: self.changes.clone(),
            work: self.work,
            traced: None,
        }
    }
}

/// A cycle of a view (`Engine.v`, `cycle_in`): the least hole of its
/// class, and the least head on it.
pub(crate) type Cycle<L> = (<L as Language>::Hole, <L as Language>::Value);

/// What a view holds of a fact (`Engine.v`, `view_value`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Held<V> {
    Unheld,
    At(V),
    Clashed,
}

impl<L: Language> Store<L> {
    /// The store of a block whose group is the only one, of a run that
    /// explains or not.
    pub(crate) fn new(explaining: bool) -> Self {
        Store {
            explaining,
            sources: SourceTable::new(),
            explained: Vec::new(),
            groups: vec![Some(Group {
                up: None,
                kind: Kind::Block,
                for_hole: None,
                chain: Box::new([GroupIndex(0)]),
                failed: false,
                children: Vec::new(),
                layer: Layer::new(),
                view: Forest::new(),
                merged: Vec::new(),
                cycles: None,
                script: std::cell::RefCell::default(),
            })],
            makers: Map::new(),
            deciders: Map::new(),
            holders: Map::new(),
            moved: 0,
            tasks: Vec::new(),
            changes: Vec::new(),
            refused_at_once: Vec::new(),
            work: Work::default(),
            traced: None,
        }
    }

    /// The block's group.
    pub(crate) fn block(&self) -> GroupIndex {
        GroupIndex(0)
    }

    /// A group opened inside `up`, its layer empty.
    pub(crate) fn open(&mut self, up: GroupIndex, kind: Kind) -> GroupIndex {
        let index = GroupIndex(u32::try_from(self.groups.len()).expect("fewer than 2^32 groups"));
        let mut chain = self.group(up).chain.to_vec();
        chain.push(index);
        self.group_mut(up).children.push(index);
        self.groups.push(Some(Group {
            up: Some(up),
            kind,
            for_hole: None,
            chain: chain.into_boxed_slice(),
            failed: false,
            children: Vec::new(),
            layer: Layer::new(),
            view: Forest::new(),
            merged: Vec::new(),
            cycles: None,
            script: std::cell::RefCell::default(),
        }));
        index
    }

    pub(crate) fn group(&self, group: GroupIndex) -> &Group<L> {
        self.groups[group.at()]
            .as_ref()
            .expect("a group of the store")
    }

    pub(crate) fn group_mut(&mut self, group: GroupIndex) -> &mut Group<L> {
        self.groups[group.at()]
            .as_mut()
            .expect("a group of the store")
    }

    pub(crate) fn layer(&self, group: GroupIndex) -> &Layer<L> {
        &self.group(group).layer
    }

    pub(crate) fn layer_mut(&mut self, group: GroupIndex) -> &mut Layer<L> {
        &mut self.group_mut(group).layer
    }

    /// Whether `group` is `around` or inside it.
    pub(crate) fn within(&self, group: GroupIndex, around: GroupIndex) -> bool {
        self.group(group).chain.contains(&around)
    }

    /// Whether `group` is inside `around` and not it.
    pub(crate) fn strictly(&self, group: GroupIndex, around: GroupIndex) -> bool {
        group != around && self.within(group, around)
    }

    /// How many groups `group`'s chain holds.
    pub(crate) fn depth(&self, group: GroupIndex) -> usize {
        self.group(group).chain.len()
    }

    /// The attempt `group` is in: the innermost group of its chain that is
    /// no round. A conflict fails it.
    pub(crate) fn attempt_of(&self, group: GroupIndex) -> GroupIndex {
        let chain = &self.group(group).chain;
        *chain
            .iter()
            .rev()
            .find(|g| self.group(**g).kind != Kind::Round)
            .unwrap_or(&chain[0])
    }

    /// Whether a group of `group`'s chain met a conflict.
    pub(crate) fn failed_at(&self, group: GroupIndex) -> bool {
        self.group(group)
            .chain
            .iter()
            .any(|g| self.group(*g).failed)
    }

    /// A conflict met in `group`, running: it fails the attempt `group` is
    /// in.
    pub(crate) fn fail(&mut self, group: GroupIndex) {
        let attempt = self.attempt_of(group);
        self.group_mut(attempt).failed = true;
    }

    /// The attempt around `group` as it was before a conflict failed it:
    /// the check of a pair met as unequal (`checks.rs`) runs the
    /// equation, on a copy of the state, where the pair was met.
    pub(crate) fn unfail(&mut self, group: GroupIndex) {
        let attempt = self.attempt_of(group);
        self.group_mut(attempt).failed = false;
    }

    // ------------------------------------------------------------ views

    /// The root of `value`'s class in `group`'s view, with the group whose
    /// forest keeps it, none where the class is `value` alone.
    fn find_kept(&self, group: GroupIndex, value: L::Value) -> (L::Value, Option<GroupIndex>) {
        let mut root = value;
        let mut kept = None;
        for level in self.group(group).chain.iter() {
            match self.group(*level).view.root(root) {
                Some(found) => {
                    root = found;
                    kept = Some(*level);
                }
                None => break,
            }
        }
        (root, kept)
    }

    /// The root of `value`'s class in `group`'s view.
    pub(crate) fn find(&mut self, group: GroupIndex, value: L::Value) -> L::Value {
        self.work.finds += 1;
        self.find_kept(group, value).0
    }

    /// The root of `value`'s class in `group`'s view, read with no count.
    pub(crate) fn class_root(&self, group: GroupIndex, value: L::Value) -> L::Value {
        self.find_kept(group, value).0
    }

    /// Whether `one` and `other` are one in `group`'s view.
    pub(crate) fn same_class(&self, group: GroupIndex, one: L::Value, other: L::Value) -> bool {
        self.find_kept(group, one).0 == self.find_kept(group, other).0
    }

    /// The summary of `value`'s class in `group`'s view.
    pub(crate) fn summary(&self, language: &L, group: GroupIndex, value: L::Value) -> Summary<L> {
        match self.find_kept(group, value) {
            (root, Some(level)) => self.group(level).view.kept(root).summary,
            (_, None) => Summary::of(language, value, &mut Vec::new()),
        }
    }

    /// The groups just inside `group` that hold an entry on the class whose
    /// root in `group`'s view is `root`.
    fn inside(&self, group: GroupIndex, root: L::Value) -> &[GroupIndex] {
        let view = &self.group(group).view;
        if view.holds(root) {
            &view.kept(root).inside
        } else {
            &[]
        }
    }

    /// `root`, a root of `group`'s view, given an entry in `group`'s forest,
    /// and in every forest around that holds none, each recorded in the
    /// root of the forest around as a group inside that holds an entry on
    /// it.
    fn ensure_entry(&mut self, language: &L, group: GroupIndex, root: L::Value) {
        if self.group(group).view.holds(root) {
            return;
        }
        let chain = self.group(group).chain.clone();
        let mut first = chain.len() - 1;
        while first > 0 && !self.group(chain[first - 1]).view.holds(root) {
            first -= 1;
        }
        let summary = if first > 0 {
            self.group(chain[first - 1]).view.kept(root).summary
        } else {
            Summary::of(language, root, &mut Vec::new())
        };
        for at in first..chain.len() {
            self.group_mut(chain[at]).view.add_root(
                root,
                ViewRoot {
                    summary,
                    inside: Vec::new(),
                },
            );
            if at > 0 {
                self.group_mut(chain[at - 1])
                    .view
                    .kept_mut(root)
                    .inside
                    .push(chain[at]);
            }
        }
    }

    /// The classes of the roots `one` and `other` of `group`'s view made one,
    /// in `group`'s view and in each view inside that holds an entry on
    /// either, from the outside in.
    fn join_view(&mut self, language: &L, group: GroupIndex, one: L::Value, other: L::Value) {
        self.work.unions += 1;
        self.ensure_entry(language, group, one);
        self.ensure_entry(language, group, other);
        let one_summary = self.group(group).view.kept(one).summary;
        let other_summary = self.group(group).view.kept(other).summary;
        // Each entry: a group, two roots of the view around just made one
        // (or, for `group`, two of its own), and their summaries there
        // before.
        let mut todo = vec![(group, one, other, one_summary, other_summary)];
        while let Some((at, one, other, one_around, other_around)) = todo.pop() {
            let view = &mut self.group_mut(at).view;
            for (root, summary) in [(one, one_around), (other, other_around)] {
                if !view.holds(root) {
                    view.add_root(
                        root,
                        ViewRoot {
                            summary,
                            inside: Vec::new(),
                        },
                    );
                }
            }
            let (one_root, other_root) = (
                view.root(one).expect("an entry"),
                view.root(other).expect("an entry"),
            );
            if one_root == other_root {
                continue;
            }
            self.changes.push(Change::Class(at, one_root));
            self.changes.push(Change::Class(at, other_root));
            let here = self.group_mut(at);
            here.merged.extend([one_root, other_root]);
            let view = &mut here.view;
            let (one_kept, other_kept) =
                (view.kept(one_root).clone(), view.kept(other_root).clone());
            let mut inside = one_kept.inside.clone();
            for g in &other_kept.inside {
                if !inside.contains(g) {
                    inside.push(*g);
                }
            }
            for g in &inside {
                todo.push((
                    *g,
                    one_root,
                    other_root,
                    one_kept.summary,
                    other_kept.summary,
                ));
            }
            view.join(
                one_root,
                other_root,
                ViewRoot {
                    summary: Summary::merge(language, &one_kept.summary, &other_kept.summary),
                    inside,
                },
            );
        }
    }

    /// The groups inside `group` whose view may hold more of the class of
    /// `root` than `group`'s: each group just inside holding an entry on it,
    /// and every group inside one of those.
    pub(crate) fn holding_inside(
        &self,
        group: GroupIndex,
        root: L::Value,
        found: &mut Vec<GroupIndex>,
    ) {
        let mut todo: Vec<GroupIndex> = self.inside(group, root).to_vec();
        while let Some(at) = todo.pop() {
            if found.contains(&at) {
                continue;
            }
            found.push(at);
            todo.extend_from_slice(&self.group(at).children);
        }
    }

    /// `group` and every group inside it, each after the group around it.
    pub(crate) fn subtree(&self, group: GroupIndex) -> Vec<GroupIndex> {
        let mut found = vec![group];
        let mut at = 0;
        while at < found.len() {
            found.extend_from_slice(&self.group(found[at]).children);
            at += 1;
        }
        found
    }

    /// `group` taken from the group around: from its list of the groups
    /// inside, and from the roots of its view that name `group` as holding
    /// an entry. Cost: `group`'s entries.
    fn detach(&mut self, group: GroupIndex) {
        self.moved += 1;
        let Some(up) = self.group(group).up else {
            return;
        };
        self.group_mut(up).children.retain(|g| *g != group);
        let keys: Vec<L::Value> = self
            .group(group)
            .view
            .members()
            .map(|(key, _)| key)
            .collect();
        let around = &mut self.group_mut(up).view;
        for key in keys {
            let root = around.root(key).expect("an entry of the group around");
            around.kept_mut(root).inside.retain(|g| *g != group);
        }
    }

    /// `group` and everything inside it gone, with what the store indexes
    /// of them. Cost: what they hold.
    pub(crate) fn clear(&mut self, group: GroupIndex) {
        let gone = self.subtree(group);
        self.detach(group);
        for at in gone {
            let removed = self.groups[at.at()].take().expect("a group of the store");
            for hole in removed.layer.made.iter() {
                if let Some(makers) = self.makers.get_mut(hole) {
                    makers.retain(|g| *g != at);
                }
            }
            for hole in removed.layer.decisions.keys() {
                if let Some(deciders) = self.deciders.get_mut(hole) {
                    deciders.retain(|g| *g != at);
                }
            }
            for fact in removed.layer.facts.keys() {
                if let Some(holders) = self.holders.get_mut(fact) {
                    holders.retain(|g| *g != at);
                }
            }
        }
    }

    /// `group`, and everything inside it, moved inside `up`: each view of
    /// them built again from its own layer, from the outside in, over the
    /// view around it now. The meetings what `up` holds more of call for
    /// are the caller's, as `keep` and a trial's copy given back tell them.
    /// Cost: the equations of their layers, a find for each side.
    pub(crate) fn rehome(&mut self, language: &L, group: GroupIndex, up: GroupIndex) {
        self.detach(group);
        self.group_mut(up).children.push(group);
        self.group_mut(group).up = Some(up);
        self.rebuild(language, group);
    }

    /// The views of `group` and of every group inside it built again from
    /// their own layers, from the outside in, over the view around.
    /// Cost: the equations of their layers, a find for each side.
    fn rebuild(&mut self, language: &L, group: GroupIndex) {
        for at in self.subtree(group) {
            let mut chain = match self.group(at).up {
                Some(around) => self.group(around).chain.to_vec(),
                None => Vec::new(),
            };
            chain.push(at);
            let here = self.group_mut(at);
            here.chain = chain.into_boxed_slice();
            here.view = Forest::new();
            here.merged = Vec::new();
            here.cycles = None;
            here.script = std::cell::RefCell::default();
            for index in 0..self.layer(at).equations.len() {
                let equality = self.layer(at).equations[index];
                let one = self.class_root(at, equality.one);
                let other = self.class_root(at, equality.other);
                if one != other {
                    self.join_view(language, at, one, other);
                }
            }
        }
    }

    /// A copy of every group strictly inside `group`, each after the group
    /// around it: what a trial sets aside (`Engine.v`, `Saved`). Cost:
    /// what they hold.
    pub(crate) fn copy_inside(&self, group: GroupIndex) -> Vec<(GroupIndex, Group<L>)> {
        self.subtree(group)
            .into_iter()
            .skip(1)
            .map(|at| (at, self.group(at).clone()))
            .collect()
    }

    /// The groups a trial set aside put back, each inside the group around
    /// it as it was, with its views built again over the store as it is
    /// now (`Engine.v`, `ended`). Its layer is told again by the caller
    /// (`given_back`). Cost: what they hold, a find for each side of each
    /// equation.
    pub(crate) fn reinstate(&mut self, language: &L, saved: Vec<(GroupIndex, Group<L>)>) {
        let inside: Set<GroupIndex> = saved.iter().map(|(at, _)| *at).collect();
        let mut tops = Vec::new();
        for (at, mut group) in saved {
            let up = group.up.expect("a group set aside is inside another");
            group.children = Vec::new();
            group.view = Forest::new();
            for hole in group.layer.made.iter() {
                self.makers.entry(*hole).or_default().push(at);
            }
            for hole in group.layer.decisions.keys() {
                self.deciders.entry(*hole).or_default().push(at);
            }
            for fact in group.layer.facts.keys() {
                self.holders.entry(*fact).or_default().push(at);
            }
            self.groups[at.at()] = Some(group);
            if !inside.contains(&up) {
                tops.push(at);
            }
            self.group_mut(up).children.push(at);
        }
        for top in tops {
            self.rebuild(language, top);
        }
    }

    /// `group`'s layer emptied of its equations and facts, the views of it
    /// and of the groups inside it built again: what was in it, to be told
    /// again (`Engine.v`, `given_back`). Cost: what the layers inside hold.
    pub(crate) fn empty_layer(
        &mut self,
        language: &L,
        group: GroupIndex,
    ) -> (Vec<Equality<L::Value>>, FactsTold<L>) {
        let layer = self.layer_mut(group);
        let equations = std::mem::take(&mut layer.equations);
        let told_by = std::mem::take(&mut layer.told_by);
        let facts: FactsTold<L> = layer
            .facts
            .iter()
            .map(|(f, v)| (*f, *v, told_by.get(f).copied().unwrap_or(Sources::NONE)))
            .collect();
        let decided: Vec<L::Hole> = layer.decisions.keys().copied().collect();
        layer.facts = Map::new();
        layer.decisions = Map::new();
        layer.own = Forest::new();
        for hole in decided {
            if let Some(deciders) = self.deciders.get_mut(&hole) {
                deciders.retain(|g| *g != group);
            }
        }
        for (fact, _, _) in &facts {
            if let Some(holders) = self.holders.get_mut(fact) {
                holders.retain(|g| *g != group);
            }
        }
        if let Some(up) = self.group(group).up {
            self.detach(group);
            self.group_mut(up).children.push(group);
        }
        self.rebuild(language, group);
        (equations, facts)
    }

    /// Whether a class one of `merged` names in `group`'s view lies on a
    /// cycle of classes: a walk from the parts of its members comes back
    /// to it. A cycle `group`'s view did not hold before a step passes
    /// through a class the step merged, so only these are walked
    /// (`cycle_in` reads the view where one is found). Cost: the classes
    /// the walks reach, each read in its size, each walk once.
    pub(crate) fn cycle_through(
        &self,
        language: &L,
        group: GroupIndex,
        merged: impl Iterator<Item = L::Value>,
    ) -> bool {
        let mut parts = Vec::new();
        let mut started: Set<L::Value> = Set::new();
        for value in merged {
            let root = self.class_root(group, value);
            if !started.insert(root) {
                continue;
            }
            let mut start = Vec::new();
            for member in self.class_members(group, root) {
                parts.clear();
                if let Shape::Head(_) = language.shape(member, &mut parts) {
                    start.extend_from_slice(&parts);
                }
            }
            if self.reaches(language, group, &start, root) {
                return true;
            }
        }
        false
    }

    /// A cycle `group`'s view holds, a value no term is (`Engine.v`,
    /// `cycle_in`): the least value of a head whose parts reach its own
    /// class through classes and parts, a class that holds a hole; with
    /// the least hole of that class. Read from what the view merged since
    /// it was last read (`least_cyclic`).
    pub(crate) fn cycle_in(&mut self, language: &L, group: GroupIndex) -> Option<Cycle<L>> {
        let value = self.least_cyclic(language, group)?;
        self.cycle_of(language, group, value)
    }

    /// The cycle at `value`, a head on a cycle: the least hole of its class.
    fn cycle_of(&self, language: &L, group: GroupIndex, value: L::Value) -> Option<Cycle<L>> {
        let hole = self.summary(language, group, value).least_hole?;
        match language.shape(hole, &mut Vec::new()) {
            Shape::Hole(hole) => Some((hole, value)),
            _ => None,
        }
    }

    /// `cycle_in` read from the whole view, as the checks read it against
    /// what the views kept (`checks.rs`); with the sides and the classes it
    /// read.
    ///
    /// A head's part reaches the head's class exactly where the part's
    /// class lies in the strongly connected component of the head's class,
    /// as the head's class reaches the part's through the head. So the
    /// components of the classes the sides of the view's equations reach
    /// are found once (`Components`), and each side is read against them.
    /// Cost: the classes the sides reach, each read in its size once.
    pub(crate) fn cycle_in_whole(
        &self,
        language: &L,
        group: GroupIndex,
    ) -> (Option<Cycle<L>>, u64) {
        let mut parts = Vec::new();
        let mut components = Components::new();
        let mut cyclic: Option<L::Value> = None;
        let mut read = 0;
        for level in self.group(group).chain.iter() {
            for equality in &self.layer(*level).equations {
                for side in [equality.one, equality.other] {
                    read += 1;
                    parts.clear();
                    if !matches!(language.shape(side, &mut parts), Shape::Head(_))
                        || self.summary(language, group, side).least_hole.is_none()
                        || cyclic.is_some_and(|least| {
                            language.compare_values(least, side) != std::cmp::Ordering::Greater
                        })
                    {
                        continue;
                    }
                    let root = self.class_root(group, side);
                    let component = components.of(self, language, group, root);
                    if parts.iter().any(|part| {
                        let at = self.class_root(group, *part);
                        components.of(self, language, group, at) == component
                    }) {
                        cyclic = Some(side);
                    }
                }
            }
        }
        read += u64::from(components.next) + components.moves;
        let found = cyclic.and_then(|value| self.cycle_of(language, group, value));
        (found, read)
    }

    /// The least side of `group`'s view's equations on a cycle, a head
    /// whose part reaches its own class, a class that holds a hole: the
    /// value `cycle_in` finds, read from what the view merged since it was
    /// last read.
    ///
    /// A view only grows until it is built again, so a side on a cycle
    /// stays on one, and the least only falls. A side found on a cycle
    /// since the last read lies on a cycle through a class merged since,
    /// at its own group or around it, or a side new since, whose class
    /// was merged as it came in: in the strongly connected component of
    /// such a class. So the components of the classes merged since are
    /// found, and the head members of their classes read against them.
    /// A view read for the first time since it was built starts from the
    /// view around, read now, as it holds the same sides and classes with
    /// its own merges more; the block's from nothing.
    ///
    /// Cost: the classes the classes merged since the last read reach,
    /// each read in its size once; a view read first, as much for each
    /// group of its chain read first.
    pub(crate) fn least_cyclic(&mut self, language: &L, group: GroupIndex) -> Option<L::Value> {
        let chain = self.group(group).chain.clone();
        let first = chain
            .iter()
            .rposition(|level| self.group(*level).cycles.is_some())
            .map_or(0, |found| found + 1);
        if first == 0 {
            self.group_mut(chain[0]).cycles = Some(Cycles {
                read: vec![0],
                least: None,
            });
            self.read_cycles(language, chain[0]);
        }
        for depth in first.max(1)..chain.len() {
            let around = self.read_cycles(language, chain[depth - 1]);
            let mut read = around.read;
            read.push(0);
            self.group_mut(chain[depth]).cycles = Some(Cycles {
                read,
                least: around.least,
            });
        }
        self.read_cycles(language, group).least
    }

    /// Whether a step read `group`'s cycles since its view was built.
    pub(crate) fn cycles_read(&self, group: GroupIndex) -> bool {
        self.group(group).cycles.is_some()
    }

    /// `group`'s cycles read up to what its chain merged now
    /// (`least_cyclic`), its view read once already.
    fn read_cycles(&mut self, language: &L, group: GroupIndex) -> Cycles<L::Value> {
        let mut cycles = self.group(group).cycles.clone().expect("a view read once");
        let mut merged = Vec::new();
        for (depth, level) in self.group(group).chain.iter().enumerate() {
            let log = &self.group(*level).merged;
            merged.extend_from_slice(&log[cycles.read[depth] as usize..]);
            cycles.read[depth] = u32::try_from(log.len()).expect("fewer than 2^32 merges");
        }
        let mut components = Components::new();
        let mut parts = Vec::new();
        let mut read: Set<u32> = Set::new();
        for root in merged {
            let class = self.class_root(group, root);
            let component = components.of(self, language, group, class);
            if !read.insert(component) {
                continue;
            }
            for class in components.classes(component).to_vec() {
                if self.summary(language, group, class).least_hole.is_none() {
                    continue;
                }
                for member in self.class_members(group, class) {
                    parts.clear();
                    if !matches!(language.shape(member, &mut parts), Shape::Head(_))
                        || cycles.least.is_some_and(|least| {
                            language.compare_values(least, member) != std::cmp::Ordering::Greater
                        })
                    {
                        continue;
                    }
                    if parts.iter().any(|part| {
                        let at = self.class_root(group, *part);
                        components.of(self, language, group, at) == component
                    }) {
                        cycles.least = Some(member);
                    }
                }
            }
        }
        self.group_mut(group).cycles = Some(cycles.clone());
        cycles
    }

    /// The classes a class of `group`'s view reaches in one move: the
    /// classes of the parts of each of its members that is a head.
    fn next_classes(&self, language: &L, group: GroupIndex, root: L::Value) -> Vec<L::Value> {
        let mut parts = Vec::new();
        let mut next = Vec::new();
        for member in self.class_members(group, root) {
            parts.clear();
            if let Shape::Head(_) = language.shape(member, &mut parts) {
                next.extend(parts.iter().map(|part| self.class_root(group, *part)));
            }
        }
        next
    }

    /// Whether a walk from `start` through `group`'s classes, each class
    /// and the parts of each of its members, meets the class whose root is
    /// `root` (`reached_from`). Each class is walked once.
    fn reaches(&self, language: &L, group: GroupIndex, start: &[L::Value], root: L::Value) -> bool {
        let mut todo: Vec<L::Value> = start.to_vec();
        let mut walked: Set<L::Value> = Set::new();
        let mut parts = Vec::new();
        while let Some(value) = todo.pop() {
            let at = self.class_root(group, value);
            if at == root {
                return true;
            }
            if !walked.insert(at) {
                continue;
            }
            for member in self.class_members(group, value) {
                parts.clear();
                if let Shape::Head(_) = language.shape(member, &mut parts) {
                    todo.extend_from_slice(&parts);
                }
            }
        }
        false
    }

    /// Every member of `value`'s class in `group`'s view. The class is held
    /// from the block's forest in to some group of the chain; there its
    /// ring names classes of the view around, each a root of that forest
    /// whose ring names the classes around it, down to the block's forest,
    /// whose ring names values. Cost: the members of the class at each
    /// level of the chain that holds it.
    pub(crate) fn class_members(&self, group: GroupIndex, value: L::Value) -> Vec<L::Value> {
        let chain = &self.group(group).chain;
        let (root, kept) = self.find_kept(group, value);
        let Some(level) = kept else {
            return vec![value];
        };
        let depth = chain
            .iter()
            .position(|at| *at == level)
            .expect("a group of the chain");
        let mut members = Vec::new();
        let mut todo = vec![(depth, root)];
        while let Some((at, key)) = todo.pop() {
            for member in self.group(chain[at]).view.class(key) {
                if at == 0 {
                    members.push(member);
                } else if self.group(chain[at - 1]).view.root(member) == Some(member) {
                    todo.push((at - 1, member));
                }
            }
        }
        members
    }

    /// What every store keeps, for the checks (`checks.rs`): each group
    /// inside its group around, with the chain of it; each entry of a view
    /// an entry of the view around; and each root's groups inside, the
    /// groups just inside that hold an entry on its class. Gives the
    /// entries of views it read: each entry three times, once from the
    /// group around and twice from its own.
    pub(crate) fn well_formed(&self) -> Result<u64, String> {
        let mut read = 0;
        for (index, slot) in self.groups.iter().enumerate() {
            let Some(group) = slot else { continue };
            let here = GroupIndex(u32::try_from(index).expect("fewer than 2^32 groups"));
            if group.chain.last() != Some(&here) {
                return Err(format!("{here:?}: its chain does not end at it"));
            }
            let children: Set<GroupIndex> = group.children.iter().copied().collect();
            let mut held: Set<(GroupIndex, L::Value)> = Set::new();
            for child in &group.children {
                let Some(inner) = &self.groups[child.at()] else {
                    return Err(format!("{here:?}: a group inside it was cleared"));
                };
                if inner.up != Some(here) || inner.chain[..inner.chain.len() - 1] != *group.chain {
                    return Err(format!("{child:?}: not inside {here:?} as its chain says"));
                }
                for (key, _) in inner.view.members() {
                    read += 1;
                    if let Some(root) = group.view.root(key) {
                        held.insert((*child, root));
                    }
                }
            }
            for (key, root) in group.view.members() {
                read += 1;
                if let Some(up) = group.up
                    && !self.group(up).view.holds(key)
                {
                    return Err(format!("{here:?}: an entry the view around holds none of"));
                }
                if key != root {
                    continue;
                }
                for inner in &group.view.kept(root).inside {
                    if !children.contains(inner) {
                        return Err(format!(
                            "{here:?}: {inner:?} holds an entry on a class and is not inside it"
                        ));
                    }
                    if !held.contains(&(*inner, root)) {
                        return Err(format!(
                            "{here:?}: {inner:?} named as holding an entry it does not hold"
                        ));
                    }
                }
            }
            if let Some(up) = group.up {
                let around = &self.group(up).view;
                for (key, _) in group.view.members() {
                    read += 1;
                    let root = around.root(key).expect("an entry of the view around");
                    if !around.kept(root).inside.contains(&here) {
                        return Err(format!(
                            "{here:?}: an entry its group around does not name it for"
                        ));
                    }
                }
            }
        }
        Ok(read)
    }

    // ------------------------------------------------------------ layers

    /// `equality` added to `group`'s layer: its closure and its decision.
    /// The view is the caller's to join.
    pub(crate) fn add_equation(
        &mut self,
        language: &L,
        group: GroupIndex,
        equality: Equality<L::Value>,
    ) {
        let mut parts = Vec::new();
        let layer = self.layer_mut(group);
        layer.equations.push(equality);
        for value in [equality.one, equality.other] {
            if !layer.own.holds(value) {
                layer
                    .own
                    .add_root(value, Summary::of(language, value, &mut parts));
            }
        }
        let one = layer.own.root(equality.one).expect("an entry");
        let other = layer.own.root(equality.other).expect("an entry");
        if one != other {
            let merged = Summary::merge(language, layer.own.kept(one), layer.own.kept(other));
            layer.own.join(one, other, merged);
        }
        if equality.by_rule
            && let Some((hole, value)) = decided_side(language, equality)
        {
            let decision = match layer.decisions.get(&hole) {
                Some(Decision::One(earlier)) if *earlier == value => Decision::One(value),
                Some(_) => Decision::Disagree,
                None => Decision::One(value),
            };
            layer.decisions.insert(hole, decision);
            let deciders = self.deciders.entry(hole).or_default();
            if !deciders.contains(&group) {
                deciders.push(group);
            }
            self.changes.push(Change::Decided(hole));
        }
    }

    /// `equality` added to `group`'s layer and its two sides made one in
    /// `group`'s view, with no meeting: a store built from the equations of
    /// a state.
    #[cfg(test)]
    pub(crate) fn assume(&mut self, language: &L, group: GroupIndex, equality: Equality<L::Value>) {
        self.add_equation(language, group, equality);
        let one = self.find(group, equality.one);
        let other = self.find(group, equality.other);
        if one != other {
            self.join_view(language, group, one, other);
        }
    }

    /// Joins the two classes of `group`'s view whose roots are `one` and
    /// `other`, which differ.
    pub(crate) fn union(
        &mut self,
        language: &L,
        group: GroupIndex,
        one: L::Value,
        other: L::Value,
    ) {
        self.join_view(language, group, one, other);
    }

    /// `hole` made in `group`.
    pub(crate) fn made_in(&mut self, language: &L, group: GroupIndex, hole: L::Hole) {
        if self.layer_mut(group).made.insert(hole) {
            self.makers.entry(hole).or_default().push(group);
            self.changes.push(Change::Made(hole));
            if !language.opened(hole) && !language.decides(hole) {
                self.work.part_holes += 1;
            }
        }
    }

    /// Whether a group of `group`'s chain made `hole`.
    pub(crate) fn made_around(&self, group: GroupIndex, hole: L::Hole) -> bool {
        self.makers
            .get(&hole)
            .is_some_and(|makers| makers.iter().any(|m| self.within(group, *m)))
    }

    /// Whether `group` or a group inside it made `hole`.
    /// The holes on the sides of `group`'s equations its script waits on
    /// (`Engine.v`, `script_of`): each hole on a side of an equation of its
    /// layer that the view around does not hold one, whose class there
    /// holds no value, and that `made_inside` says was not made inside it.
    ///
    /// The view around only grows until `group`'s view is built again, so
    /// a side it drops stays dropped: the census keeps the sides left
    /// (`Script`), and reads the equations told since and those sides. A
    /// hole made inside the group stays so as holes are made, and may stop
    /// being so only where a group is moved or cleared: the sides found
    /// made are read again after one.
    ///
    /// Cost: the equations told since the last read, and the sides left
    /// not made inside; after a group moved or cleared, every side left.
    pub(crate) fn script_holes(
        &self,
        language: &L,
        group: GroupIndex,
        made_inside: impl Fn(L::Hole) -> bool,
    ) -> Vec<L::Hole> {
        let up = self.group(group).up;
        let open_around = |side: &ScriptSide<L>| {
            let one_already = match up {
                Some(around) => self.same_class(around, side.one, side.other),
                None => side.one == side.other,
            };
            !one_already
                && match up {
                    Some(around) => self.summary(language, around, side.side).values == 0,
                    None => true,
                }
        };
        let mut script = self.group(group).script.borrow_mut();
        let script = &mut *script;
        if script.moved != self.moved {
            script.open.append(&mut script.made);
            script.moved = self.moved;
        }
        script.open.retain(open_around);
        let equations = &self.layer(group).equations;
        let mut parts = Vec::new();
        for equality in &equations[script.read as usize..] {
            for side in [equality.one, equality.other] {
                parts.clear();
                if let Shape::Hole(hole) = language.shape(side, &mut parts) {
                    let side = ScriptSide {
                        one: equality.one,
                        other: equality.other,
                        side,
                        hole,
                    };
                    if open_around(&side) {
                        script.open.push(side);
                    }
                }
            }
        }
        script.read = u32::try_from(equations.len()).expect("fewer than 2^32 equations");
        let mut holes = Vec::new();
        let made = &mut script.made;
        script.open.retain(|side| {
            if made_inside(side.hole) {
                made.push(*side);
                false
            } else {
                holes.push(side.hole);
                true
            }
        });
        holes
    }

    /// `script_holes` read from every equation of `group`'s layer, as the
    /// checks read it against what the census kept (`checks.rs`).
    pub(crate) fn script_holes_whole(
        &self,
        language: &L,
        group: GroupIndex,
        made_inside: impl Fn(L::Hole) -> bool,
    ) -> Vec<L::Hole> {
        let up = self.group(group).up;
        let mut holes = Vec::new();
        let mut parts = Vec::new();
        for equality in &self.layer(group).equations {
            let one_already = match up {
                Some(around) => self.same_class(around, equality.one, equality.other),
                None => equality.one == equality.other,
            };
            if one_already {
                continue;
            }
            for side in [equality.one, equality.other] {
                parts.clear();
                if let Shape::Hole(hole) = language.shape(side, &mut parts) {
                    let open_around = match up {
                        Some(around) => self.summary(language, around, side).values == 0,
                        None => true,
                    };
                    if open_around && !made_inside(hole) {
                        holes.push(hole);
                    }
                }
            }
        }
        holes
    }

    pub(crate) fn made_inside(&self, group: GroupIndex, hole: L::Hole) -> bool {
        self.makers
            .get(&hole)
            .is_some_and(|makers| makers.iter().any(|m| self.within(*m, group)))
    }

    /// The groups that made `hole`.
    pub(crate) fn makers(&self, hole: L::Hole) -> &[GroupIndex] {
        self.makers.get(&hole).map_or(&[], Vec::as_slice)
    }

    /// The groups whose own layer decided `hole`.
    pub(crate) fn deciders(&self, hole: L::Hole) -> &[GroupIndex] {
        self.deciders.get(&hole).map_or(&[], Vec::as_slice)
    }

    /// The groups whose own layer holds `fact`.
    pub(crate) fn holders(&self, fact: L::Fact) -> &[GroupIndex] {
        self.holders.get(&fact).map_or(&[], Vec::as_slice)
    }

    pub(crate) fn holders_mut(&mut self, fact: L::Fact) -> Option<&mut Vec<GroupIndex>> {
        self.holders.get_mut(&fact)
    }

    /// Every group of the store.
    pub(crate) fn groups(&self) -> impl Iterator<Item = GroupIndex> + '_ {
        self.groups.iter().enumerate().filter_map(|(index, slot)| {
            slot.as_ref()
                .map(|_| GroupIndex(u32::try_from(index).expect("fewer than 2^32 groups")))
        })
    }

    /// `fact` held at `value` in `group`'s own layer.
    pub(crate) fn hold_fact(&mut self, group: GroupIndex, fact: L::Fact, value: L::Value) {
        self.layer_mut(group).facts.insert(fact, value);
        let holders = self.holders.entry(fact).or_default();
        if !holders.contains(&group) {
            holders.push(group);
        }
        self.changes.push(Change::Fact(fact));
    }

    // ------------------------------------------------------------ reads

    /// The one head of `hole`'s class in `group`'s view, with its number
    /// of parts (`class_head`).
    pub(crate) fn class_head(
        &self,
        language: &L,
        group: GroupIndex,
        hole: L::Hole,
    ) -> Option<(L::Head, u32)> {
        self.summary(language, group, language.hole_value(hole))
            .the_head()
    }

    /// The decision of `hole` in `group`'s view: what the innermost layer
    /// that decides it decided, where its decisions agree.
    pub(crate) fn decision_of(&self, group: GroupIndex, hole: L::Hole) -> Option<L::Value> {
        for level in self.group(group).chain.iter().rev() {
            match self.layer(*level).decisions.get(&hole) {
                Some(Decision::One(value)) => return Some(*value),
                Some(Decision::Disagree) => return None,
                None => {}
            }
        }
        None
    }

    /// What `group`'s own layer decided of `hole`.
    pub(crate) fn own_decision(
        &self,
        group: GroupIndex,
        hole: L::Hole,
    ) -> Option<Decision<L::Value>> {
        self.layer(group).decisions.get(&hole).copied()
    }

    /// What `group`'s view holds of `fact`: Root's value and the layers of
    /// its chain, joined.
    pub(crate) fn view_join(
        &self,
        language: &L,
        root: &Facts<L>,
        group: GroupIndex,
        fact: L::Fact,
    ) -> Held<L::Value> {
        let mut held = root
            .get(&fact)
            .map_or(Held::Unheld, |value| Held::At(*value));
        for level in self.group(group).chain.iter() {
            if let Some(value) = self.layer(*level).facts.get(&fact) {
                held = match held {
                    Held::Unheld => Held::At(*value),
                    Held::At(earlier) => language
                        .fact_join(fact, earlier, *value)
                        .map_or(Held::Clashed, Held::At),
                    Held::Clashed => Held::Clashed,
                };
            }
        }
        held
    }

    /// The value `hole` is settled at in `group`'s view: none where its
    /// class holds no value (`settled_value`).
    pub(crate) fn settled_value(
        &self,
        language: &L,
        group: GroupIndex,
        hole: L::Hole,
    ) -> Option<L::Value> {
        let value = language.hole_value(hole);
        (self.summary(language, group, value).values > 0)
            .then(|| self.value_settled(language, group, value))
    }

    /// `value` read through `group`'s classes (`value_settled`): where its
    /// class has one head, the canonical member with each part read
    /// through; else its least value; else its least hole. A class met
    /// again on the way down settles at its canonical member. The walk is
    /// a loop over a stack of the heads it is inside: it reads each class
    /// on a way down once, and ends on the language's measure, each part
    /// lying below its value.
    pub(crate) fn value_settled(
        &self,
        language: &L,
        group: GroupIndex,
        value: L::Value,
    ) -> L::Value {
        struct Inside<V, H> {
            head: H,
            root: V,
            parts: Vec<V>,
            settled: Vec<V>,
        }
        let mut path: Vec<Inside<L::Value, L::Head>> = Vec::new();
        let mut roots: Set<L::Value> = Set::new();
        let mut next = value;
        loop {
            // what `next` settles at, or the head it opens
            let (root, kept) = self.find_kept(group, next);
            let summary = match kept {
                Some(level) => self.group(level).view.kept(root).summary,
                None => Summary::of(language, next, &mut Vec::new()),
            };
            let mut done = match summary.canonical() {
                None => summary.least_hole.unwrap_or(next),
                Some(canonical) => {
                    let mut parts = Vec::new();
                    // rebuilt over the canonical member's own head, of the
                    // class's key; a leaf, no hole under it, is its own
                    match (summary.the_head(), language.shape(canonical, &mut parts)) {
                        (Some(_), Shape::Head(head))
                            if !roots.contains(&root) && !parts.is_empty() =>
                        {
                            roots.insert(root);
                            next = parts[0];
                            path.push(Inside {
                                head,
                                root,
                                parts,
                                settled: Vec::new(),
                            });
                            continue;
                        }
                        _ => canonical,
                    }
                }
            };
            // `done` settles the part the innermost head waits for
            loop {
                let Some(inside) = path.last_mut() else {
                    return done;
                };
                inside.settled.push(done);
                if inside.settled.len() < inside.parts.len() {
                    next = inside.parts[inside.settled.len()];
                    break;
                }
                let inside = path.pop().expect("a head");
                roots.remove(&inside.root);
                done = language.with_parts(inside.head, &inside.settled);
            }
        }
    }
}

/// The strongly connected components of the classes of a view, as each
/// class's moves to the classes of its heads' parts give them, found on
/// demand from the classes asked (Tarjan, "Depth-first search and linear
/// graph algorithms", SIAM J. Comput. 1972), as a loop over a stack.
/// Time: each class reached once, with its members and their parts.
struct Components<V> {
    /// Each class reached, by its root: its component once found, else
    /// the order it was reached in and the least it reaches on the stack.
    reached: Map<V, Reached>,
    /// The classes reached whose component is not found yet.
    open: Vec<V>,
    next: u32,
    /// The classes of each component found, by its number.
    classes: Vec<Vec<V>>,
    /// The moves read from the classes reached.
    moves: u64,
}

#[derive(Clone, Copy)]
enum Reached {
    Open { order: u32, low: u32 },
    Found(u32),
}

impl<V: Copy + Eq + std::hash::Hash> Components<V> {
    fn new() -> Self {
        Components {
            reached: Map::new(),
            open: Vec::new(),
            next: 0,
            classes: Vec::new(),
            moves: 0,
        }
    }

    /// The classes of the component `component`.
    fn classes(&self, component: u32) -> &[V] {
        &self.classes[component as usize]
    }

    /// The component of the class `root`.
    fn of<L: Language<Value = V>>(
        &mut self,
        store: &Store<L>,
        language: &L,
        group: GroupIndex,
        root: V,
    ) -> u32 {
        if let Some(Reached::Found(component)) = self.reached.get(&root) {
            return *component;
        }
        // Each frame: a class, the classes it moves to, how many are read.
        let mut walk: Vec<(V, Vec<V>, usize)> = Vec::new();
        self.enter(root);
        let next = store.next_classes(language, group, root);
        self.moves += next.len() as u64;
        walk.push((root, next, 0));
        while let Some((class, next, read)) = walk.last_mut() {
            let class = *class;
            if let Some(to) = next.get(*read).copied() {
                *read += 1;
                match self.reached.get(&to).copied() {
                    None => {
                        self.enter(to);
                        let next = store.next_classes(language, group, to);
                        self.moves += next.len() as u64;
                        walk.push((to, next, 0));
                    }
                    Some(Reached::Open { order, .. }) => self.lower(class, order),
                    Some(Reached::Found(_)) => {}
                }
                continue;
            }
            walk.pop();
            let Some(Reached::Open { order, low }) = self.reached.get(&class).copied() else {
                unreachable!("a class walked is open until its component is found")
            };
            if low == order {
                let component =
                    u32::try_from(self.classes.len()).expect("fewer than 2^32 components");
                let mut classes = Vec::new();
                while let Some(member) = self.open.pop() {
                    self.reached.insert(member, Reached::Found(component));
                    classes.push(member);
                    if member == class {
                        break;
                    }
                }
                self.classes.push(classes);
            }
            // the class walked from takes the least this one reached; where
            // this one rooted its component, that is no lower than its own
            if let Some((around, _, _)) = walk.last() {
                let around = *around;
                self.lower(around, low);
            }
        }
        match self.reached.get(&root) {
            Some(Reached::Found(component)) => *component,
            _ => unreachable!("the class asked is found when its walk ends"),
        }
    }

    fn enter(&mut self, class: V) {
        let order = self.next;
        self.next += 1;
        self.reached
            .insert(class, Reached::Open { order, low: order });
        self.open.push(class);
    }

    /// `class`'s least reached lowered to `to`.
    fn lower(&mut self, class: V, to: u32) {
        if let Some(Reached::Open { low, .. }) = self.reached.get_mut(&class) {
            *low = (*low).min(to);
        }
    }
}

/// The holes `value` names, down its parts (`holes_in`); none where a part
/// does not lie below its value by the language's measure, which only a
/// value the fault `Unmeasured` names makes. A loop over a stack of the
/// parts left: the language's measure bounds its depth.
pub(crate) fn holes_in<L: Language>(language: &L, value: L::Value) -> Option<Vec<L::Hole>> {
    let mut holes = Vec::new();
    let mut todo = vec![value];
    let mut parts = Vec::new();
    while let Some(at) = todo.pop() {
        parts.clear();
        match language.shape(at, &mut parts) {
            Shape::Hole(hole) => holes.push(hole),
            Shape::Head(_) => {
                let depth = language.depth(at);
                if parts.iter().any(|part| language.depth(*part) >= depth) {
                    return None;
                }
                todo.extend(parts.iter().rev());
            }
            Shape::Leaf(_) | Shape::Other | Shape::Waits => {}
        }
    }
    Some(holes)
}

/// The hole a decision is of, and its value: the hole is on either side.
pub(crate) fn decided_side<L: Language>(
    language: &L,
    equality: Equality<L::Value>,
) -> Option<(L::Hole, L::Value)> {
    let mut parts = Vec::new();
    if let Shape::Hole(hole) = language.shape(equality.one, &mut parts) {
        return Some((hole, equality.other));
    }
    if let Shape::Hole(hole) = language.shape(equality.other, &mut parts) {
        return Some((hole, equality.one));
    }
    None
}
