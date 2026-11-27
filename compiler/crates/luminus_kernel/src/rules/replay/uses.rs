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
//! `through_refined`).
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
//! Time: O(1) for each use, and for a record used by its fields, its
//! fields once where its scope ends. Space: one slot for each local
//! bound, and one for each field a path names.

use super::trail::{Trailed, TrailedMap};
use super::{Analysis, At, Entered, Match, Paths, Rule, Using};
use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::Spot;
use crate::rules::count::{Event, Fault, FaultKind, SubjectKind};
use crate::rules::run::{Run, Wrong};
use crate::rules::value::{Origin, Value};

/// What a `match` counted at a slot: its number, how many of its branches
/// used the slot, and where one did.
type Counted = (u32, u32, Option<Spot>);

/// The slot of a local, or of a field of one.
#[derive(Clone, Copy)]
struct Node {
    used: Option<Spot>,
    field: u32,
    parent: Option<u32>,
    first_child: Option<u32>,
    next: Option<u32>,
    /// The binder of the local it is a part of.
    binder: u32,
    /// The `match` whose branches were last counted here, how many of
    /// them used it, and where one did.
    stamp: u32,
    agree: u32,
    joined: Option<Spot>,
    /// Whether a pattern opened the record here into names, which hold
    /// its fields from there.
    opened: bool,
}

/// What the count keeps of a `match` whose branches run.
#[derive(Clone, Copy)]
struct Branches {
    trail: usize,
    /// The binders bound before it: one bound inside is of one branch.
    binders: usize,
    bound: usize,
    /// Where the slots its branches filled begin in `Uses::touched`.
    touched: usize,
    /// Where the first branch that returns ends.
    first_end: Option<Spot>,
    /// The slot of the scrutinee that the default branch in work was
    /// given back, with where the `match` had used it.
    given_back: Option<(u32, Spot)>,
}

/// The count's state. Each structure keeps its changes while the engine
/// reads ahead (`trail.rs`).
pub(super) struct Uses {
    nodes: Trailed<Node>,
    /// The slot of each binder.
    slots: Trailed<u32>,
    /// The slots filled since the innermost `match` started.
    trail: Trailed<u32>,
    /// The binders in scope that are checked where their scope ends.
    bound: Trailed<u32>,
    /// The slot each subject that was taken apart filled, by its event.
    taken: TrailedMap<u32, u32>,
    /// The slot of each record a pattern opened, by the event of its
    /// subject: its fields stay in it.
    opened: TrailedMap<u32, u32>,
    branches: Trailed<Branches>,
    /// The slots the branches of each `match` open filled, each with what
    /// the `match` around it had counted there, which stands again where
    /// this one ends.
    touched: Trailed<(u32, Counted)>,
    /// Where `bound` stood where each function around began.
    functions: Trailed<usize>,
}

/// Where the structures of `Uses` stood.
#[derive(Clone, Copy)]
pub(super) struct UsesMark([usize; 9]);

impl Uses {
    pub(super) fn new() -> Self {
        Self {
            nodes: Trailed::new(),
            slots: Trailed::new(),
            trail: Trailed::new(),
            bound: Trailed::new(),
            taken: TrailedMap::new(),
            opened: TrailedMap::new(),
            branches: Trailed::new(),
            touched: Trailed::new(),
            functions: Trailed::new(),
        }
    }

    pub(super) fn keep(&mut self, keeping: bool) {
        self.nodes.keep(keeping);
        self.slots.keep(keeping);
        self.trail.keep(keeping);
        self.bound.keep(keeping);
        self.taken.keep(keeping);
        self.opened.keep(keeping);
        self.branches.keep(keeping);
        self.touched.keep(keeping);
        self.functions.keep(keeping);
    }

    pub(super) fn mark(&self) -> UsesMark {
        UsesMark([
            self.nodes.mark(),
            self.slots.mark(),
            self.trail.mark(),
            self.bound.mark(),
            self.taken.mark(),
            self.opened.mark(),
            self.branches.mark(),
            self.touched.mark(),
            self.functions.mark(),
        ])
    }

    pub(super) fn back(&mut self, UsesMark(mark): UsesMark) {
        self.nodes.back(mark[0]);
        self.slots.back(mark[1]);
        self.trail.back(mark[2]);
        self.bound.back(mark[3]);
        self.taken.back(mark[4]);
        self.opened.back(mark[5]);
        self.branches.back(mark[6]);
        self.touched.back(mark[7]);
        self.functions.back(mark[8]);
    }

    /// Changes a slot.
    fn change(&mut self, node: u32, change: impl FnOnce(&mut Node)) {
        let mut entry = self.nodes[node as usize];
        change(&mut entry);
        self.nodes.set(node as usize, entry);
    }

    fn node(&mut self, binder: u32, parent: Option<u32>, field: u32) -> u32 {
        self.nodes.push(Node {
            used: None,
            field,
            parent,
            first_child: None,
            next: None,
            binder,
            stamp: 0,
            agree: 0,
            joined: None,
            opened: false,
        });
        self.nodes.len() as u32 - 1
    }

    fn child(&self, node: u32, field: u32) -> Option<u32> {
        let mut at = self.nodes[node as usize].first_child;
        while let Some(child) = at {
            if self.nodes[child as usize].field == field {
                return Some(child);
            }
            at = self.nodes[child as usize].next;
        }
        None
    }

    /// The first use found in the parts of a node, in the order of the
    /// parts and each before its own: a walk with a stack of its own, so
    /// a path of many fields nests nothing. O(the nodes under it).
    fn used_below(&self, node: u32) -> Option<Spot> {
        let mut pending = vec![self.nodes[node as usize].first_child];
        while let Some(at) = pending.pop() {
            let Some(child) = at else {
                continue;
            };
            let found = self.nodes[child as usize].used;
            if found.is_some() {
                return found;
            }
            pending.push(self.nodes[child as usize].next);
            pending.push(self.nodes[child as usize].first_child);
        }
        None
    }

    /// The slot of a field of a slot, made where no path named it yet.
    fn part(&mut self, node: u32, field: u32) -> u32 {
        if let Some(child) = self.child(node, field) {
            return child;
        }
        let binder = self.nodes[node as usize].binder;
        let child = self.node(binder, Some(node), field);
        let next = self.nodes[node as usize].first_child;
        self.change(child, |entry| entry.next = next);
        self.change(node, |entry| entry.first_child = Some(child));
        child
    }

    /// The slot a path reaches from the slot of a binder.
    fn locate(&mut self, binder: u32, path: &[u32]) -> u32 {
        let mut node = self.slots[binder as usize];
        for &field in path {
            node = self.part(node, field);
        }
        node
    }

    /// Fills the slot of a binder at a path. The answer is the earlier
    /// use that forbids it: of the slot, or of a whole it is a part of.
    fn consume<U>(
        &mut self,
        paths: &Paths<U>,
        binder: u32,
        path: &[u32],
        place: Spot,
    ) -> Option<Spot> {
        let node = self.locate(binder, path);
        if let Some(first) = self.used_in_a_whole(node) {
            return Some(first);
        }
        // A whole used after a part of it is refused, and is used all the
        // same: no path is then said to lack the parts left.
        let part = self.used_below(node);
        self.change(node, |entry| entry.used = Some(place));
        if !paths.matches.is_empty() {
            self.trail.push(node);
        }
        part
    }

    /// The use of a slot, or of a whole it is a part of, nearest first.
    /// O(the fields of its path).
    fn used_in_a_whole(&self, node: u32) -> Option<Spot> {
        let mut whole = Some(node);
        while let Some(at) = whole {
            if let Some(first) = self.nodes[at as usize].used {
                return Some(first);
            }
            whole = self.nodes[at as usize].parent;
        }
        None
    }

    /// Where the path to here used the slot of a binder at a path, or
    /// a whole it is a part of: the use a use of it would come after.
    /// None where neither was used. A path no use named yet is read at the
    /// slot of its longest part that one did, and makes no slot. O(the
    /// fields of the path).
    pub(super) fn used_on_the_way(&self, binder: u32, path: &[u32]) -> Option<Spot> {
        let mut node = *self.slots.get(binder as usize)?;
        for &field in path {
            match self.child(node, field) {
                Some(child) => node = child,
                None => break,
            }
        }
        self.used_in_a_whole(node)
    }

    /// How far along a path of a binder the first record a pattern
    /// opened into names stands: a token at the path is held by those
    /// names where it stands before the end, and is that record where it
    /// stands at the end. None where none was opened on the way.
    /// O(the fields of the path).
    pub(super) fn opened_on_the_way(&self, binder: u32, path: &[u32]) -> Option<usize> {
        let mut node = *self.slots.get(binder as usize)?;
        for (at, &field) in path.iter().enumerate() {
            if self.nodes[node as usize].opened {
                return Some(at);
            }
            node = self.child(node, field)?;
        }
        self.nodes[node as usize].opened.then_some(path.len())
    }

    /// The fields from a local to a node.
    fn path_of(&self, mut node: u32) -> Vec<u32> {
        let mut path = Vec::new();
        while let Some(parent) = self.nodes[node as usize].parent {
            path.push(self.nodes[node as usize].field);
            node = parent;
        }
        path.reverse();
        path
    }
}

impl<'s, R: Run<'s>> Analysis<'s, R> for Uses {
    fn left(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        _events: &[Event<R::Unknown>],
        entered: Entered<R::Unknown>,
    ) -> Rule<'s, (), R> {
        // A field read of a value with no name leaves the other fields
        // with nothing to reach them.
        if let At::Project {
            whole,
            field,
            named: false,
            ..
        } = entered.at
            && !paths.erased()
            && check.leaves_a_part(whole, field)?
        {
            check.fault(FaultKind::PartLeft, None, None);
        }
        Ok(())
    }

    fn bound(
        &mut self,
        _check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        events: &[Event<R::Unknown>],
        index: usize,
    ) -> Rule<'s, (), R> {
        let Event::Bind { inside, field, .. } = events[index] else {
            return Err(Wrong::Malformed.into());
        };
        let opened = inside.and_then(|event| self.opened.get(&event).copied());
        let binder = paths.binders.len() as u32 - 1;
        // A field of a record that has a slot is that part of the slot:
        // the record keeps the fields no name takes, and its scope
        // answers for them all.
        let node = match opened {
            Some(whole) => self.part(whole, field),
            None => {
                self.bound.push(binder);
                self.node(binder, None, 0)
            }
        };
        self.slots.push(node);
        Ok(())
    }

    fn used(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        events: &[Event<R::Unknown>],
        using: &Using<R::Unknown>,
    ) -> Rule<'s, (), R> {
        // What the checker computes counts nothing.
        if paths.before_constant(using.binder) || matches!(using.base, At::Checked) {
            return Ok(());
        }
        let (local, base, place, binder) = (using.local, using.base, using.place, using.binder);
        let (whole, depth) = {
            let binder = &paths.binders[binder as usize];
            (binder.held, binder.depth)
        };
        let mut held = whole;
        for &(_, type_, mark) in &using.parts {
            held = check.held(mark, type_, held)?;
        }
        let path: Vec<u32> = using.parts.iter().map(|part| part.0).collect();
        let fault = |check: &mut Check<'s, R>, kind, other| {
            check.count.faults.push(Fault {
                kind,
                local: Some(local),
                path: path.clone(),
                place,
                other,
                stuck: None,
                type_: None,
            });
        };
        // A function closes over what is erased alone; the function of
        // a join point is code of the one around it, and reads the rest
        // but a value used once, which it is given.
        if paths
            .closures
            .last()
            .is_some_and(|&closure| depth <= closure)
            && whole != Held::Ghost
        {
            fault(check, FaultKind::Captured, None);
            return Ok(());
        }
        if depth < paths.functions.len() as u32 && matches!(whole, Held::Linear | Held::Tracked) {
            fault(check, FaultKind::JoinCaptured, None);
            return Ok(());
        }
        if matches!(
            check.state.region.locals[local.0].origin,
            Origin::Join { .. }
        ) && !matches!(base, At::Callee)
        {
            fault(check, FaultKind::JoinNotCalled, None);
            return Ok(());
        }
        let refused = match (base, held) {
            (At::Opened { event }, _) => {
                // Opening a record uses nothing of it: each field is used
                // through the name the pattern gives it, or by its path. A
                // record of no field has no name to carry its use: opening
                // it uses it whole.
                let Event::EnterSubject {
                    kind: SubjectKind::Opened { type_ },
                    ..
                } = events[event as usize]
                else {
                    return Err(Wrong::Malformed.into());
                };
                let no_field = check
                    .record(type_)?
                    .is_some_and(|record| record.fields() == 0);
                let node = self.locate(binder, &path);
                self.opened.insert(event, node);
                self.change(node, |entry| entry.opened = true);
                if !no_field {
                    return Ok(());
                }
                None
            }
            (At::Taken { event }, _) => {
                if held.once() {
                    let node = self.locate(binder, &path);
                    self.taken.insert(event, node);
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
            if held.once() {
                self.consume(paths, binder, &path, place);
            }
        } else if held.once()
            && let Some(first) = self.consume(paths, binder, &path, place)
        {
            fault(check, FaultKind::UsedTwice, Some(first));
        }
        Ok(())
    }

    fn function_begins(&mut self, _paths: &Paths<R::Unknown>) {
        self.functions.push(self.bound.len());
    }

    fn function_ends(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        place: Spot,
    ) -> Rule<'s, (), R> {
        let bound = self.functions.pop().ok_or(Wrong::Malformed)?;
        self.close(check, paths, bound, place)
    }

    fn branches_begin(
        &mut self,
        paths: &Paths<R::Unknown>,
        _events: &[Event<R::Unknown>],
        _index: usize,
    ) {
        self.branches.push(Branches {
            trail: self.trail.len(),
            binders: paths.binders.len(),
            bound: self.bound.len(),
            touched: self.touched.len(),
            first_end: None,
            given_back: None,
        });
    }

    fn branch_ends(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        place: Spot,
    ) -> Rule<'s, (), R> {
        self.given_back_ends(check, paths, place)?;
        self.branch_ended(check, paths, place)
    }

    fn branches_end(&mut self, paths: &Paths<R::Unknown>, ended: &Match<R::Unknown>) {
        let Some(branches) = self.branches.pop() else {
            return;
        };
        let touched = self.touched.split_off(branches.touched);
        if ended.returning == 0 {
            return;
        }
        for (node, around) in touched {
            self.change(node, |entry| {
                entry.used = entry.joined;
                (entry.stamp, entry.agree, entry.joined) = around;
            });
            if !paths.matches.is_empty() {
                self.trail.push(node);
            }
        }
    }

    fn event(
        &mut self,
        _check: &mut Check<'s, R>,
        _paths: &Paths<R::Unknown>,
        events: &[Event<R::Unknown>],
        index: usize,
    ) -> Rule<'s, (), R> {
        if let Event::GivenBack { subject } = events[index]
            && let Some(&node) = self.taken.get(&subject)
            && let Some(used) = self.nodes[node as usize].used
        {
            self.change(node, |entry| entry.used = None);
            let open = self
                .branches
                .update_last(|branches| branches.given_back = Some((node, used)));
            if !open {
                return Err(Wrong::Malformed.into());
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
    fn given_back_ends<'s, R: Run<'s>>(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        place: Spot,
    ) -> Rule<'s, (), R> {
        let branches = *self.branches.last().ok_or(Wrong::Malformed)?;
        let Some((node, first)) = branches.given_back else {
            return Ok(());
        };
        self.branches
            .update_last(|branches| branches.given_back = None);
        let trail = branches.trail;
        if self.nodes[node as usize].used.is_some() {
            if let Some(at) = self.trail[trail..]
                .iter()
                .rposition(|filled| *filled == node)
            {
                self.trail.remove(trail + at);
            }
            return Ok(());
        }
        self.change(node, |entry| entry.used = Some(first));
        if !paths.never_returns && self.used_below(node).is_none() {
            let binder = &paths.binders[self.nodes[node as usize].binder as usize];
            check.count.faults.push(Fault {
                kind: FaultKind::NeverUsed,
                local: Some(binder.local),
                path: self.path_of(node),
                place: binder.place,
                other: Some(place),
                stuck: None,
                type_: None,
            });
        }
        Ok(())
    }

    /// The end of a branch: the locals it bound are checked, and the
    /// slots it filled are counted for its `match` and emptied.
    fn branch_ended<'s, R: Run<'s>>(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        place: Spot,
    ) -> Rule<'s, (), R> {
        let (bound, trail, binders) = {
            let branches = self.branches.last().ok_or(Wrong::Malformed)?;
            (branches.bound, branches.trail, branches.binders)
        };
        let ended = paths.matches.last().ok_or(Wrong::Malformed)?;
        let (number, returning) = (ended.number, ended.returning);
        self.close(check, paths, bound, place)?;
        let filled = self.trail.split_off(trail);
        let filled = self.whole_by_fields(check, paths, filled, binders)?;
        let returns = !paths.never_returns;
        let branches = *self.branches.last().ok_or(Wrong::Malformed)?;
        let mut agreed = 0;
        let mut lacking = Vec::new();
        for node in filled {
            let entry = self.nodes[node as usize];
            if entry.binder as usize >= binders {
                continue;
            }
            let used = entry.used;
            if !returns {
                self.change(node, |entry| entry.used = None);
                continue;
            }
            if entry.stamp == number {
                self.change(node, |entry| {
                    entry.used = None;
                    entry.agree += 1;
                });
                agreed += 1;
            } else {
                self.touched
                    .push((node, (entry.stamp, entry.agree, entry.joined)));
                self.change(node, |entry| {
                    entry.used = None;
                    entry.stamp = number;
                    entry.agree = returning;
                    entry.joined = used;
                });
                agreed += 1;
                if returning > 1 {
                    lacking.push((node, branches.first_end));
                }
            }
        }
        if returns {
            if agreed != self.touched.len() - branches.touched {
                for at in branches.touched..self.touched.len() {
                    let node = self.touched[at].0;
                    if self.nodes[node as usize].agree != returning {
                        self.change(node, |entry| entry.agree = returning);
                        lacking.push((node, Some(place)));
                    }
                }
            }
            if branches.first_end.is_none() {
                self.branches
                    .update_last(|branches| branches.first_end = Some(place));
            }
        }
        for (node, other) in lacking {
            let entry = &self.nodes[node as usize];
            let Some(used) = entry.joined else { continue };
            check.count.faults.push(Fault {
                kind: FaultKind::BranchesDisagree,
                local: Some(paths.binders[entry.binder as usize].local),
                path: self.path_of(node),
                place: used,
                other,
                stuck: None,
                type_: None,
            });
        }
        Ok(())
    }

    /// The nodes a branch filled, where a local bound before its `match`
    /// was used by its fields, every field held once among them: the
    /// local, used whole, in place of those fields (`language/memory.md`,
    /// Records: branches agree path by path). So a branch that uses a
    /// record whole and one that uses it field by field agree. O(the nodes
    /// filled, and the fields of each such record).
    fn whole_by_fields<'s, R: Run<'s>>(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        filled: Vec<u32>,
        binders: usize,
    ) -> Rule<'s, Vec<u32>, R> {
        let mut roots: Vec<u32> = Vec::new();
        for &node in &filled {
            let mut root = node;
            while let Some(parent) = self.nodes[root as usize].parent {
                root = parent;
            }
            if root != node
                && (self.nodes[root as usize].binder as usize) < binders
                && self.nodes[root as usize].used.is_none()
                && !roots.contains(&root)
            {
                roots.push(root);
            }
        }
        if roots.is_empty() {
            return Ok(filled);
        }
        let mut whole = Vec::new();
        for root in roots {
            let binder = &paths.binders[self.nodes[root as usize].binder as usize];
            let (local, held) = (binder.local, binder.held);
            let type_ = check.state.region.locals[local.0].type_;
            if self
                .unused(check, root, type_, Value::Local(local), held)?
                .is_none()
            {
                whole.push(root);
            }
        }
        let below = |uses: &Self, mut node: u32, root: u32| {
            while let Some(parent) = uses.nodes[node as usize].parent {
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
                    let used = self.nodes[node as usize].used;
                    self.change(node, |entry| entry.used = None);
                    if self.nodes[root as usize].used.is_none() {
                        self.change(root, |entry| entry.used = used);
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
    fn close<'s, R: Run<'s>>(
        &mut self,
        check: &mut Check<'s, R>,
        paths: &Paths<R::Unknown>,
        bound: usize,
        end: Spot,
    ) -> Rule<'s, (), R> {
        for binder in self.bound.split_off(bound) {
            let (local, held, place, ends) = {
                let binder = &paths.binders[binder as usize];
                (binder.local, binder.held, binder.place, binder.ends)
            };
            if (paths.never_returns && !ends) || !held.once() {
                continue;
            }
            let node = self.slots[binder as usize];
            let type_ = check.state.region.locals[local.0].type_;
            if let Some(path) = self.unused(check, node, type_, Value::Local(local), held)? {
                check.count.faults.push(Fault {
                    kind: FaultKind::NeverUsed,
                    local: Some(local),
                    path,
                    place,
                    other: Some(end),
                    stuck: None,
                    type_: None,
                });
            }
        }
        Ok(())
    }

    /// The first part of a value held once that no use filled; none where
    /// it is used whole or by every field that is used once. O(1) for a
    /// value used whole, and the fields of a record used by its fields.
    fn unused<'s, R: Run<'s>>(
        &self,
        check: &mut Check<'s, R>,
        node: u32,
        type_: Value<R::Unknown>,
        value: Value<R::Unknown>,
        held: Held,
    ) -> Rule<'s, Option<Vec<u32>>, R> {
        let entry = &self.nodes[node as usize];
        if entry.used.is_some() {
            return Ok(None);
        }
        if entry.first_child.is_none() {
            return Ok(Some(Vec::new()));
        }
        let Some(mut record) = check.record(type_)? else {
            return Ok(Some(Vec::new()));
        };
        for field in 0..record.fields() {
            let Some(telescope) = &mut record.telescope else {
                break;
            };
            let mark = check.next_binder(telescope)?.mark;
            let field_type = check.parameter(telescope)?;
            let projected = check.state.project(&check.work, value, field)?;
            check.give(telescope, projected)?;
            let field_held = check.held(mark, field_type, held)?;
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

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether a record has a field used once other than one field.
    fn leaves_a_part(&mut self, whole: Value<R::Unknown>, read: u32) -> Rule<'s, bool, R> {
        let Some(mut record) = self.record(whole)? else {
            return Ok(false);
        };
        for field in 0..record.fields() {
            let Some(telescope) = &mut record.telescope else {
                break;
            };
            let mark = self.next_binder(telescope)?.mark;
            let type_ = self.parameter(telescope)?;
            let variable = self.state.region.local(type_);
            self.give(telescope, variable)?;
            if field != read && self.held(mark, type_, Held::Linear)?.once() {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
