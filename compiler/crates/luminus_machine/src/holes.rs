//! The holes (Machine.v "the holes"; ALGORITHM.md "The holes").
//!
//! A layer binds a hole at most once: to a value, as first told in the view
//! of the space that told it, or to another hole. A binding is a fact of
//! the layer, `Fact::Made`, so the spaces that bind a hole are its holders,
//! as for every fact. A space's view of the holes is its own layer first,
//! then the layers around it: the innermost holder on its chain.
//!
//! The engine never unifies. A tell `x = v` leads each side to an unbound
//! hole or to a value with a head (`lead`); it binds the unbound hole, of
//! two the one its maker does not decide, else the one made deeper, or of
//! two made in one space the later by the language's order of holes, to
//! the other. Where both sides lead to
//! values that are not one value, the two classes they lead to are one:
//! for every pair of them not posted on the teller's line, a task in the
//! teller's space asks the language's equation, the pair in the
//! language's order (`Rules::equating`), and its refusal fails the attempt
//! the space is in, standing at the hole the pair was met at that the
//! language's order puts first.
//!
//! What a space binds of the holes made outside it, which the view around
//! it leaves unbound, is its script (`Space::script`): it keeps the space
//! from being stable, as a task waiting on such a hole does, and is
//! counted in the spaces around it as a task is (`recount_script`). Where
//! a layer around comes to bind a hole a space inside binds too, the space
//! inside gets an equation of the two values (`bound_in`).
//!
//! A hole its maker decides (`Rules::decided`) is bound by its rule alone
//! (`Verb::Decide`), to a value or to another hole: what a reader of its
//! binding reads in every order. A tell leads no further than such a
//! hole (`lead_told`): of two holes a tell meets, the other is bound to
//! it, and a tell that would bind it, or a second binding of it to
//! another value, ends the run at the fault of the rules (Machine.v
//! `resolve_tell`, `decides`, `Twice`; `Fault::Twice`).
//!
//! As a step ends, a space whose view holds a cycle that the view around
//! it does not fails, the earliest in the text first (`refute_cycles`).
//! The cycles are Machine.v's `cycle_in`: a binding the view sees, to a
//! value with a head that reaches its own hole through the bindings the
//! view sees. A cycle a step closes passes through the last binding it
//! made, so each binding searches for the views it closes one in
//! (`cycles_closed`, ALGORITHM.md "The holes").
//!
//! Time: a lead crosses O(d) layers for each link it follows; a binding is
//! O(1) and an equation task for each holder of the hole inside the binder;
//! a read of entailment visits each pair of values once (Huet). The search
//! for cycles at a binding is O(the holes reached · the layers that bind
//! each), each at O(d) for the binding a view sees. A view it ends in is
//! checked by one search of that view, and a space that fails by a cycle
//! is named with the binding Machine.v logs, by a scan of the bindings its
//! view and the view around see.

use luminus_rules::{Cell, Reason, Refusal, Rules, Runs, Shape, ValueId};
use luminus_structures::Set;

use crate::names::Context;
use crate::spaces::{Fact, Failure};
use crate::task::{Bottom, Frame, State, Task};
use crate::{Machine, SpaceId, TaskId};

/// Where a hole or a value leads in a view: an unbound hole, or a value
/// with a head.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Lead {
    Hole(Cell),
    Term(ValueId),
}

/// A hole and a value compared in a view (Machine.v `compared`): the same
/// term once every hole is followed; not yet, with the unbound holes where
/// they differ; or apart, with two heads that differ.
pub(crate) enum Compared {
    Same,
    Unsettled(Vec<Cell>),
    Apart,
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// The head of `value`, its arguments pushed onto `parts`.
    pub(crate) fn shape(&self, value: ValueId, parts: &mut Vec<ValueId>) -> Shape {
        self.rules.shape(value, self.world, parts)
    }

    /// The innermost space on `space`'s chain whose layer holds `fact`.
    pub(crate) fn innermost_holder(&self, space: SpaceId, fact: Fact) -> Option<SpaceId> {
        self.holders
            .get(&fact)
            .into_iter()
            .flatten()
            .copied()
            .filter(|holder| self.within(space, *holder))
            .reduce(|inner, other| {
                if self.within(other, inner) {
                    other
                } else {
                    inner
                }
            })
    }

    /// What `space`'s view binds `hole` to.
    pub(crate) fn binding_seen(&self, space: SpaceId, hole: Cell) -> Option<ValueId> {
        let holder = self.innermost_holder(space, Fact::Made(hole))?;
        self.space(holder).layer.get(Fact::Made(hole))
    }

    /// Where `hole` leads in `space`'s view.
    pub(crate) fn lead_hole(&self, space: SpaceId, mut hole: Cell) -> Lead {
        let mut parts = Vec::new();
        loop {
            let Some(bound) = self.binding_seen(space, hole) else {
                return Lead::Hole(hole);
            };
            parts.clear();
            match self.shape(bound, &mut parts) {
                Shape::Refers(next) => hole = next,
                Shape::Rigid(_) => return Lead::Term(bound),
            }
        }
    }

    /// The last hole of the chain `hole` leads through in `space`'s view:
    /// the root of its class (the census of reads).
    pub(crate) fn root_hole(&self, space: SpaceId, mut hole: Cell) -> Cell {
        let mut parts = Vec::new();
        loop {
            let Some(bound) = self.binding_seen(space, hole) else {
                return hole;
            };
            parts.clear();
            match self.shape(bound, &mut parts) {
                Shape::Refers(next) => hole = next,
                Shape::Rigid(_) => return hole,
            }
        }
    }

    /// The rule the last verb of task `id` came from (the census).
    pub(crate) fn yielder(&self, id: crate::TaskId) -> &'static str {
        self.yielders.get(&id).copied().unwrap_or("-")
    }

    /// Where `value` leads in `space`'s view.
    pub(crate) fn lead_value(&self, space: SpaceId, value: ValueId) -> Lead {
        match self.shape(value, &mut Vec::new()) {
            Shape::Refers(hole) => self.lead_hole(space, hole),
            Shape::Rigid(_) => Lead::Term(value),
        }
    }

    /// The holes `value` names, read as it was told: what a tell of it
    /// waits to be made around the teller.
    pub(crate) fn holes_named(&self, value: ValueId) -> Vec<Cell> {
        let mut holes = Vec::new();
        let mut seen = Set::new();
        let mut pending = vec![value];
        let mut parts = Vec::new();
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            parts.clear();
            match self.shape(value, &mut parts) {
                Shape::Refers(hole) => holes.push(hole),
                Shape::Rigid(_) => pending.extend(parts.iter().rev()),
            }
        }
        holes
    }

    /// `hole` and `value` compared in `space`'s view, each pair of values
    /// met once (Machine.v `hole_compared`).
    pub(crate) fn compare(&self, space: SpaceId, hole: Cell, value: ValueId) -> Compared {
        let mut unsettled = Vec::new();
        let mut seen = Set::new();
        let mut pending = vec![(self.lead_hole(space, hole), self.lead_value(space, value))];
        let (mut first, mut second) = (Vec::new(), Vec::new());
        while let Some(pair) = pending.pop() {
            match pair {
                (Lead::Hole(a), Lead::Hole(b)) => {
                    if a != b {
                        unsettled.extend([a, b]);
                    }
                }
                (Lead::Hole(a), Lead::Term(_)) | (Lead::Term(_), Lead::Hole(a)) => {
                    unsettled.push(a)
                }
                (Lead::Term(a), Lead::Term(b)) => {
                    if a == b || !seen.insert((a, b)) {
                        continue;
                    }
                    first.clear();
                    second.clear();
                    let (Shape::Rigid(head), Shape::Rigid(other)) =
                        (self.shape(a, &mut first), self.shape(b, &mut second))
                    else {
                        unreachable!("a lead to a term is a value with a head")
                    };
                    if head != other || first.len() != second.len() {
                        return Compared::Apart;
                    }
                    for (a, b) in first.iter().zip(&second).rev() {
                        pending.push((self.lead_value(space, *a), self.lead_value(space, *b)));
                    }
                }
            }
        }
        if unsettled.is_empty() {
            Compared::Same
        } else {
            Compared::Unsettled(unsettled)
        }
    }

    /// What a read of `hole` at least `value` waits on (Machine.v
    /// `hole_waits`): the unbound holes where the two differ, or the hole
    /// itself where they are the same or apart.
    pub(crate) fn hole_waits(&self, space: SpaceId, hole: Cell, value: ValueId) -> Vec<Fact> {
        match self.compare(space, hole, value) {
            Compared::Same | Compared::Apart => vec![Fact::Made(hole)],
            Compared::Unsettled(holes) => holes.into_iter().map(Fact::Made).collect(),
        }
    }

    /// The head `hole` has in `space`'s view, once it has one.
    pub(crate) fn hole_head(&self, space: SpaceId, hole: Cell) -> Option<ValueId> {
        if !hole.is_hole() {
            return None;
        }
        match self.lead_hole(space, hole) {
            Lead::Term(value) => match self.shape(value, &mut Vec::new()) {
                Shape::Rigid(head) => Some(head),
                Shape::Refers(_) => unreachable!("a lead to a term is a value with a head"),
            },
            Lead::Hole(_) => None,
        }
    }
}

/// Who told an equation: the questions open in the task that told it,
/// where one did.
#[derive(Clone, Copy)]
pub(crate) struct Teller {
    pub open: Option<crate::Open>,
}

/// The question of a pair where the language declares no equation: no rule
/// answers it, so it refuses.
struct NoEquation;

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// The equation `hole = value` told in `space` (Machine.v `equated`),
    /// by `teller`.
    pub(crate) fn equated(&mut self, space: SpaceId, hole: Cell, value: ValueId, teller: Teller) {
        let lead_value = match self.shape(value, &mut Vec::new()) {
            Shape::Refers(other) => self.lead_told(space, other),
            Shape::Rigid(_) => Lead::Term(value),
        };
        match (self.lead_told(space, hole), lead_value) {
            (Lead::Hole(a), Lead::Hole(b)) => {
                if a == b {
                    return;
                }
                // A hole its maker decides is bound by its rule alone: the
                // other is bound to it.
                match (self.decided(a), self.decided(b)) {
                    (true, true) => return self.twice(a, space),
                    (true, false) => {
                        let to = self.rules.hole_value(a, self.world);
                        return self.bound_in(space, b, to, None, teller);
                    }
                    (false, true) => {
                        let to = self.rules.hole_value(b, self.world);
                        return self.bound_in(space, a, to, None, teller);
                    }
                    (false, false) => {}
                }
                let maker = |hole| {
                    self.maker_around(space, hole)
                        .expect("a hole a space sees is made around it")
                };
                let (made_a, made_b) = (maker(a), maker(b));
                // Of two made in one space, the later by the language's order
                // of holes, which reads what their makers said they are; of
                // two it finds equal, which only holes made where they stand
                // reach, the one first made at the later place.
                let a_deeper = if made_a == made_b {
                    let described = |hole: Cell| self.names.description(hole);
                    let value = |hole| self.rules.hole_value(hole, self.world);
                    let at = |hole| self.space(made_a).made_at[&hole];
                    match self
                        .rules
                        .order_of_values((value(a), value(b)), self.world, &described)
                    {
                        std::cmp::Ordering::Equal => self.earlier(at(b), at(a)),
                        order => order.is_gt(),
                    }
                } else {
                    self.within(made_a, made_b)
                };
                let (bound, to) = if a_deeper { (a, b) } else { (b, a) };
                let to = self.rules.hole_value(to, self.world);
                self.bound_in(space, bound, to, None, teller);
            }
            (Lead::Hole(a), Lead::Term(_)) | (Lead::Term(_), Lead::Hole(a)) if self.decided(a) => {
                self.twice(a, space)
            }
            (Lead::Hole(a), Lead::Term(term)) | (Lead::Term(term), Lead::Hole(a)) => {
                self.bound_in(space, a, term, None, teller)
            }
            (Lead::Term(a), Lead::Term(b)) => {
                if a != b {
                    if luminus_structures::census::census_on() {
                        let root = self.root_hole(space, hole);
                        luminus_structures::census::second_value(root.index() as u64);
                    }
                    self.add_equation(space, hole, (a, b), teller);
                }
            }
        }
    }

    /// `hole` bound to `value` in `space`'s layer (Machine.v `bound_in`).
    /// Each space inside it, but those inside `skip`, that binds the hole
    /// too gets a task that equates the two values: what `space` binds
    /// now stands around its own binding. `teller` is open in the task
    /// that told the binding, where one did.
    pub(crate) fn bound_in(
        &mut self,
        space: SpaceId,
        hole: Cell,
        value: ValueId,
        skip: Option<SpaceId>,
        teller: Teller,
    ) {
        if hole.is_hole() {
            luminus_structures::census::told(hole.index() as u64);
        }
        let fact = Fact::Made(hole);
        let unbound_around = self
            .space(space)
            .around
            .is_some_and(|around| self.binding_seen(around, hole).is_none());
        let inside: Vec<SpaceId> = self
            .holders
            .get(&fact)
            .into_iter()
            .flatten()
            .copied()
            .filter(|holder| {
                self.strictly(*holder, space) && skip.is_none_or(|skip| !self.within(*holder, skip))
            })
            .collect();
        debug_assert!(
            self.space(space).layer.get(fact).is_none(),
            "a layer binds a hole once"
        );
        self.space_mut(space).layer.set(fact, value);
        self.holders.entry(fact).or_default().push(space);
        self.note_settled_written();
        self.note_bound(hole);
        let closed = self.cycles_closed(space, hole, value);
        self.cycles.extend(closed);
        if unbound_around && !self.made_inside(space, fact) {
            self.space_mut(space).script.push(hole);
            self.recount_script(space);
        }
        let holders: Vec<SpaceId> = self
            .holders
            .get(&fact)
            .cloned()
            .unwrap_or_default()
            .into_iter()
            .filter(|holder| self.strictly(*holder, space))
            .collect();
        for holder in holders {
            let script = &self.space(holder).script;
            if script.contains(&hole) {
                self.space_mut(holder).script.retain(|named| *named != hole);
                self.recount_script(holder);
            }
        }
        for holder in inside {
            let own = self
                .space(holder)
                .layer
                .get(fact)
                .expect("a holder binds the hole");
            // Two bindings of a hole its maker decides are two of its rule's.
            if self.decided(hole) && own != value {
                return self.twice(hole, holder);
            }
            self.add_equation(holder, hole, (own, value), teller);
        }
        self.wake(fact);
    }

    /// The language's equation of `first` and `second`, two values told of
    /// `hole`, in `space` (Machine.v `equation_posted`): the values
    /// `space`'s view holds equal to each are one with those it holds
    /// equal to the other, so every pair of the two classes is posted
    /// (`equation_one`). A value told a hole meets every value of the
    /// hole's class, not the first told alone: the language's equation
    /// may take two values as one and tell their parts nothing, so a part
    /// met with the first value alone would be one with that value's part
    /// alone, which follows the order (the holes' program S4). Time:
    /// O(the two classes, and their product).
    pub(crate) fn add_equation(
        &mut self,
        space: SpaceId,
        hole: Cell,
        (first, second): (ValueId, ValueId),
        teller: Teller,
    ) {
        let (ones, others) = (self.class_of(space, first), self.class_of(space, second));
        for &one in &ones {
            for &other in &others {
                if one != other {
                    self.equation_one(space, hole, (one, other), teller);
                }
            }
        }
    }

    /// Whether the maker of `hole` decides it (`Rules::decided`).
    pub(crate) fn decided(&self, hole: Cell) -> bool {
        self.rules.decided(self.names.description(hole), self.world)
    }

    /// Where a tell of `hole` leads in `space`'s view (Machine.v
    /// `resolve_tell`): as `lead_hole`, but no further than a hole its
    /// maker decides, which a tell never moves past.
    fn lead_told(&self, space: SpaceId, mut hole: Cell) -> Lead {
        let mut parts = Vec::new();
        loop {
            if self.decided(hole) {
                return Lead::Hole(hole);
            }
            let Some(bound) = self.binding_seen(space, hole) else {
                return Lead::Hole(hole);
            };
            parts.clear();
            match self.shape(bound, &mut parts) {
                Shape::Refers(next) => hole = next,
                Shape::Rigid(_) => return Lead::Term(bound),
            }
        }
    }

    /// `hole`, which its maker decides, bound by its rule to `value` in
    /// `space` (Machine.v `decides`): where the view binds it already to
    /// another value, the fault of the rules. Any other hole is told it.
    pub(crate) fn decided_by_its_rule(
        &mut self,
        space: SpaceId,
        hole: Cell,
        value: ValueId,
        teller: Teller,
    ) {
        if !self.decided(hole) {
            return self.equated(space, hole, value, teller);
        }
        match self.binding_seen(space, hole) {
            Some(bound) if bound == value => {}
            Some(_) => self.twice(hole, space),
            None => self.bound_in(space, hole, value, None, teller),
        }
    }

    /// The fault of the rules: `hole`, which its maker decides, is told in
    /// `space` by another than its rule.
    fn twice(&mut self, hole: Cell, space: SpaceId) {
        if self.fault.is_none() {
            self.fault = Some(crate::Fault::Twice {
                hole,
                seen_in: self.space(space).name,
            });
        }
    }

    /// The values the equations posted on `space`'s line hold equal to
    /// `value`, `value` first: its class. Time: O(the class, each equation
    /// of it read once, with the spaces that hold it).
    pub(crate) fn class_of(&self, space: SpaceId, value: ValueId) -> Vec<ValueId> {
        let mut equal = vec![value];
        let mut seen = Set::new();
        seen.insert(value);
        let mut next = 0;
        while next < equal.len() {
            let value = equal[next];
            next += 1;
            for key in self.equated_by.get(&value).into_iter().flatten() {
                if self.innermost_holder(space, Fact::Posted(*key)).is_none() {
                    continue;
                }
                let (first, second) = self.equations[key];
                let other = if first == value { second } else { first };
                if seen.insert(other) {
                    equal.push(other);
                }
            }
        }
        equal
    }

    /// The pair `first`, `second`, in the language's order: one pair for
    /// either orientation. Two values the order finds equal stay as met.
    fn ordered_pair(&self, first: ValueId, second: ValueId) -> (ValueId, ValueId) {
        let described = |hole: Cell| self.names.description(hole);
        match self
            .rules
            .order_of_values((first, second), self.world, &described)
        {
            std::cmp::Ordering::Greater => (second, first),
            _ => (first, second),
        }
    }

    /// One equation of two values, met at `hole`, posted in `space` as an
    /// action is: where it is posted there or in a space around already,
    /// nothing; else a task in `space` performs it, and a refusal of it
    /// fails the attempt the space is in. The pair keeps every hole it was
    /// met at (`met_at`), and a refusal stands at the one the language's
    /// order puts first. Where the language declares none, the task
    /// refuses. It works for the block whose work `space` is, as every task
    /// in it does, so it reads that block's facts: its question is open,
    /// assuming nothing. It is asked under the tell of a task with `teller`
    /// open, where one told it.
    fn equation_one(
        &mut self,
        space: SpaceId,
        hole: Cell,
        (first, second): (ValueId, ValueId),
        teller: Teller,
    ) {
        let (first, second) = self.ordered_pair(first, second);
        let met = self.met_at.entry((first, second)).or_default();
        if !met.contains(&hole) {
            met.push(hole);
        }
        let open = match self.block_around(space) {
            Some(block) => self.names.open(crate::Open::NONE, block, None),
            None => crate::Open::NONE,
        };
        // A language that declares no equation has its pair asked of no
        // rule, on a view that holds the two, which refuses: each value is
        // a head of its own.
        let equation = self.rules.equating(first, second, self.world);
        let key = match equation {
            Some(asked) => self.names.key(asked, None),
            None => {
                let pair = self.names.scope_of(&[crate::names::Binding {
                    kind: first,
                    value: Some(second),
                    known: None,
                }]);
                let asked = luminus_rules::Asked {
                    question: std::any::TypeId::of::<NoEquation>(),
                    value: luminus_rules::Value::id(()),
                };
                self.names.key(asked, pair)
            }
        };
        let posted = Fact::Posted(key);
        if self.innermost_holder(space, posted).is_some() {
            return;
        }
        if self.equations.insert(key, (first, second)).is_none() {
            self.equated_by.entry(first).or_default().push(key);
            self.equated_by.entry(second).or_default().push(key);
        }
        self.note_settled_written();
        self.note_equated(first, second);
        self.space_mut(space)
            .layer
            .set(posted, luminus_rules::Value::id(()));
        self.holders.entry(posted).or_default().push(space);
        // The equation runs as an action's run, which names the holes made
        // in it, where its value is placed, under the name of the space it
        // is posted in, whichever tell made it (Machine.v `equating`).
        let base = self.names.run_place(self.space(space).name, key);
        let context = Context {
            scope: None,
            forces: None,
            open,
            place: self.names.enter(base),
            stage: luminus_rules::Stage::PROPAGATION,
            run: Some(crate::Run {
                action: key,
                outside: self.names.depth_of_place(base),
            }),
        };
        let bottom = Bottom::Equation { first, second };
        let mut task = Task::asking(luminus_rules::Verb::Leave, bottom, context, space);
        let started = equation.and_then(|question| {
            let declared = self.rules.declared(question)?;
            let (rule, dispatch) = self.first_rule(question, declared)?;
            Some(Frame {
                rule,
                question,
                key: self.names.key(question, None),
                asker: context,
                dispatch,
                recording: None,
            })
        });
        task.state = match started {
            Some(frame) => {
                task.context.open = self.names.equation_open(open, frame.key, teller.open);
                task.frames.push(frame);
                State::Resume(luminus_rules::Reply::Start)
            }
            None => State::Return(Err(Refusal::Reason(Reason::NoEntry))),
        };
        let id = self.add_task(task);
        self.ready(id);
    }

    /// An equation's task ended with `answer` (Machine.v `back_to`,
    /// `EquateOf`).
    pub(crate) fn equation_ended(
        &mut self,
        id: TaskId,
        first: ValueId,
        second: ValueId,
        answer: luminus_rules::Answer,
    ) {
        let (space, under) = (self.task(id).space, self.task(id).context.open);
        self.remove_task(id);
        if let Err(refused) = answer {
            let hole = self.first_met((first, second));
            self.conflict(
                space,
                Failure::Unequal {
                    hole,
                    described: self.names.description(hole),
                    first,
                    second,
                    refused,
                },
                under,
            );
        }
    }

    /// Of the holes the pair was met at, the one the language's order of
    /// values puts first, each read as a value that refers to it.
    fn first_met(&self, pair: (ValueId, ValueId)) -> Cell {
        let described = |hole: Cell| self.names.description(hole);
        self.met_at[&pair]
            .iter()
            .copied()
            .reduce(|least, other| {
                let value = |hole| self.rules.hole_value(hole, self.world);
                match self.rules.order_of_values(
                    (value(other), value(least)),
                    self.world,
                    &described,
                ) {
                    std::cmp::Ordering::Less => other,
                    _ => least,
                }
            })
            .expect("an equation was met at a hole")
    }

    // ------------------------------------------------------------ scripts

    /// What `space` binds of the holes made outside it that the view around
    /// it leaves unbound (Machine.v `script_of`), by a scan of its layer:
    /// what the audit holds `Space::script` to.
    pub(crate) fn script_by_scan(&self, space: SpaceId) -> Vec<Cell> {
        let Some(around) = self.space(space).around else {
            return Vec::new();
        };
        self.space(space)
            .layer
            .entries()
            .into_iter()
            .filter_map(|(fact, _)| match fact {
                Fact::Made(hole)
                    if !self.made_inside(space, fact)
                        && self.binding_seen(around, hole).is_none() =>
                {
                    Some(hole)
                }
                _ => None,
            })
            .collect()
    }

    /// `space`'s script with `hole`, a fact of its layer, read again, as
    /// `script_by_scan` reads it, the rest as it stands: what changes it
    /// where only where `hole` is made has. The script keeps the order of
    /// the layer, so `hole` goes where its place in the layer puts it.
    /// True where the script changed. Time: O(the script), with no read
    /// of the layer but `hole`'s.
    pub(crate) fn script_again(&mut self, space: SpaceId, hole: Cell) -> bool {
        let Some(around) = self.space(space).around else {
            return false;
        };
        let layer = &self.space(space).layer;
        let Some(at) = layer.position(Fact::Made(hole)) else {
            return false;
        };
        let belongs =
            !self.made_inside(space, Fact::Made(hole)) && self.binding_seen(around, hole).is_none();
        let script = &self.space(space).script;
        let index = script.partition_point(|other| {
            layer
                .position(Fact::Made(*other))
                .expect("a hole of the script is a fact of the layer")
                < at
        });
        let holds = script.get(index) == Some(&hole);
        if belongs == holds {
            return false;
        }
        let script = &mut self.space_mut(space).script;
        if belongs {
            script.insert(index, hole);
        } else {
            script.remove(index);
        }
        true
    }

    /// The spaces `space`'s script keeps from being stable, from its own
    /// out: those whose frame does not hold the maker of a hole it names.
    fn script_active_in(&self, space: SpaceId) -> Vec<SpaceId> {
        let script = &self.space(space).script;
        let mut spaces = Vec::new();
        let mut at = Some(space);
        while let Some(outer) = at
            && script
                .iter()
                .any(|hole| !self.made_inside(self.frame_of(outer), Fact::Made(*hole)))
        {
            spaces.push(outer);
            at = self.space(outer).around;
        }
        spaces
    }

    /// The script of `space` counted again in the spaces it keeps from
    /// being stable.
    pub(crate) fn recount_script(&mut self, space: SpaceId) {
        self.uncount_script(space);
        let active: Vec<(SpaceId, u64)> = self
            .script_active_in(space)
            .into_iter()
            .map(|outer| (outer, self.space(outer).born))
            .collect();
        for (outer, _) in &active {
            self.counted_space(*outer).active += 1;
        }
        self.counted_space(space).script_counted = active;
    }

    /// A space whose counts change: as a task's counts do, they go by no
    /// trail, since a trial that fails counts again what it gives back.
    fn counted_space(&mut self, id: SpaceId) -> &mut crate::spaces::Space {
        self.spaces.get_mut(id).expect("a live space")
    }

    /// The script of `space` counted in no space; a space gone, or made
    /// again at its handle, is passed over.
    pub(crate) fn uncount_script(&mut self, space: SpaceId) {
        let counted = std::mem::take(&mut self.counted_space(space).script_counted);
        for (outer, born) in counted {
            if let Some(counted) = self.spaces.get_mut(outer)
                && counted.born == born
            {
                counted.active -= 1;
                if counted.active == 0 {
                    self.mark_stable(outer);
                }
            }
        }
    }

    /// The scripts of `space` and every space inside it counted again: what
    /// is around them, or what made their holes, changed.
    pub(crate) fn recount_scripts_within(&mut self, space: SpaceId) {
        for inner in self.subtree(space) {
            self.recount_script(inner);
        }
    }

    // ------------------------------------------------------------ cycles

    /// Whether `hole` is reached from `value` in `space`'s view, `hole`'s
    /// own bindings left out (Machine.v `occurs`).
    fn reaches(&self, space: SpaceId, value: ValueId, hole: Cell) -> bool {
        let mut seen = Set::new();
        let mut pending = vec![value];
        let mut parts = Vec::new();
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            parts.clear();
            match self.shape(value, &mut parts) {
                Shape::Refers(reached) if reached == hole => return true,
                Shape::Refers(reached) => pending.extend(self.binding_seen(space, reached)),
                Shape::Rigid(_) => pending.extend(parts.iter().copied()),
            }
        }
        false
    }

    /// The views in which `hole`, just bound to `value` in `binder`, closes
    /// a cycle (ALGORITHM.md "The holes"). The search goes from `value`
    /// through the bindings of the binder's view and, where it meets a hole
    /// that a space inside binds too, through that space's binding in its
    /// view; each value is marked once in each view. A view that sees
    /// `hole` bound in `binder` holds a cycle where `value` reaches `hole`
    /// in it, and every such view is inside or is one the search ends in.
    fn cycles_closed(&self, binder: SpaceId, hole: Cell, value: ValueId) -> Vec<SpaceId> {
        let mut ends = Vec::new();
        let mut seen = Set::new();
        let mut pending = vec![(value, binder)];
        let mut parts = Vec::new();
        while let Some((at, view)) = pending.pop() {
            if !seen.insert((at, view)) {
                continue;
            }
            parts.clear();
            match self.shape(at, &mut parts) {
                Shape::Refers(reached) if reached == hole => ends.push(view),
                Shape::Refers(reached) => {
                    let fact = Fact::Made(reached);
                    pending.extend(self.binding_seen(view, reached).map(|bound| (bound, view)));
                    for inner in self.holders.get(&fact).into_iter().flatten() {
                        if self.strictly(*inner, view) {
                            let bound = self.space(*inner).layer.get(fact);
                            pending.extend(bound.map(|bound| (bound, *inner)));
                        }
                    }
                }
                Shape::Rigid(_) => pending.extend(parts.iter().map(|part| (*part, view))),
            }
        }
        let mut closed = Set::new();
        ends.into_iter()
            .filter(|view| {
                closed.insert(*view)
                    && self.innermost_holder(*view, Fact::Made(hole)) == Some(binder)
                    && self.reaches(*view, value, hole)
            })
            .collect()
    }

    /// A binding `space`'s view sees, to a value with a head that reaches
    /// its own hole (Machine.v `cycle_in`): the layers from `space` out,
    /// each latest first.
    pub(crate) fn cycle_in(&self, space: SpaceId) -> Option<(Cell, ValueId)> {
        self.chain(space).into_iter().find_map(|holder| {
            let layer = &self.space(holder).layer;
            layer
                .entries()
                .into_iter()
                .rev()
                .find_map(|(fact, value)| match fact {
                    Fact::Made(hole)
                        if self.innermost_holder(space, fact) == Some(holder)
                            && matches!(self.shape(value, &mut Vec::new()), Shape::Rigid(_))
                            && self.reaches(space, value, hole) =>
                    {
                        Some((hole, value))
                    }
                    _ => None,
                })
        })
    }

    /// As a step ends, every space whose view holds a cycle that the view
    /// around it does not fails, the earliest in the text first (Machine.v
    /// `refuted`). A view that holds one is a view a binding of the step
    /// closed one in, or is inside one, and fails with it.
    pub(crate) fn refute_cycles(&mut self) {
        if self.cycles.is_empty() {
            return;
        }
        let views = std::mem::take(&mut self.cycles);
        loop {
            let refuted = views
                .iter()
                .copied()
                .filter(|space| self.spaces.get(*space).is_some() && *space != self.root)
                .filter_map(|space| {
                    let cycle = self.cycle_in(space)?;
                    let around = self.space(space).around.expect("a space inside Root");
                    self.cycle_in(around).is_none().then_some((space, cycle))
                })
                .reduce(|least, other| {
                    if self.earlier(self.space(other.0).name, self.space(least.0).name) {
                        other
                    } else {
                        least
                    }
                });
            let Some((space, (hole, value))) = refuted else {
                break;
            };
            self.conflict(space, Failure::Cycle(hole, value), crate::Open::NONE);
        }
        self.cycles.clear();
    }
}

impl<'w, W: Runs + 'w, R: Rules<'w, W>> Machine<'w, W, R> {
    /// The value `space` settles `hole` at (Machine.v `settled_value`): of
    /// the values the equations posted on its line hold equal to the value
    /// the hole leads to, each read where it leads, the least by the
    /// language's order, which is total; none where it leads to no value.
    pub(crate) fn settled_value(&self, space: SpaceId, hole: Cell) -> Option<ValueId> {
        let Lead::Term(lead) = self.lead_hole(space, hole) else {
            return None;
        };
        let equal = self.class_of(space, lead);
        // A value that refers to a hole is read as that hole is: where it
        // leads.
        let described = |hole: Cell| self.names.description(hole);
        let mut least = lead;
        for value in equal {
            let Lead::Term(value) = self.lead_value(space, value) else {
                continue;
            };
            if self
                .rules
                .order_of_values((value, least), self.world, &described)
                .is_lt()
            {
                least = value;
            }
        }
        Some(least)
    }
}
