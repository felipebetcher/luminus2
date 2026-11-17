//! The collection of what a run of the machine made and nothing reaches.
//!
//! **Young and old.** The region notes where it stood when the
//! outermost run of the machine began (`Young`). What is older never
//! moves and is not freed before its check ends: the rules outside the
//! machine hold such values by index, in frames of Rust nobody can
//! walk. What the run made is young, and is held only by what a
//! collection is shown:
//!
//! - the control and the stack of the machine (`evaluate.rs`), which are
//!   the only place a run holds a value between two of its turns;
//! - the cells and the slots of older values that the run wrote
//!   (`Region::written`), the store list of Appel, "Simple generational
//!   garbage collection and fast allocation", 1989;
//! - the neutral of each definition mentioned during the run
//!   (`Region::mentions`);
//! - the answers kept during the run, `through` and `stuck`, each kept
//!   only while the neutral it is about is alive, and the entries of the
//!   trail, likewise.
//!
//! So a collection runs only at the head of the loop of the outermost
//! run, where no helper of a turn and no nested run is in work, and the
//! rules never see a value move: evaluation calls no comparison.
//!
//! **What a cell holds.** Two rules make most of what a run made
//! unreachable, and without them a collection frees nothing, since the
//! cell of each neutral holds the next step of its reduction:
//!
//! - a forced suspension is its value: the collection writes the value
//!   wherever the suspension stood (GHC, `rts/sm/Evac.c`, `case IND`);
//! - a neutral whose steps end at a value that is no neutral, with
//!   nothing read on the way that a refinement gave, has that value for
//!   its cell (`NeutralNode::whole`), written where an opening ends
//!   (`evaluate.rs`, `Pending::Opening`) and, for the neutrals that led
//!   there, here. The steps between are a shortcut of conversion and
//!   what a rule of computation reads of a value that still waits
//!   (`computation.rs`); neither reads them once the weak head is a
//!   value. Rocq overwrites a thunk with its weak head the same way
//!   (`kernel/cClosure.ml`, `update`), and Lean keeps only the weak
//!   head of the term asked (`type_checker.cpp`, `whnf`).
//!
//! **The algorithm.** Mark from the roots with a stack of its own, then
//! slide the kept entries of each table down in their order
//! (`luminus_structures::Marks`). The order is kept, so a run of
//! arguments stays a run, a frame over the last arguments of a
//! constructor stays over them, and a local made later still has the
//! greater index. A slot of a frame is kept through each environment
//! that sees it, as far as that environment sees; a sequence that is
//! being filled keeps every slot it reserved.
//!
//! **What every node and every kept answer owes.** A node says once
//! which of its fields name a value of the region (`each`), and both
//! walks read that. A new kind of node is a table of `Young`, an `each`,
//! and its lines in `Marker` and in `Region::collect`. A new answer the
//! machine keeps during a run is asked again in `Region::collect`. A
//! new place a run holds a value across two turns is shown by
//! `State::collect`. After a collection: every index a root or a kept
//! node holds names the value it named before, no kept node names a
//! node that was dropped, and nothing older than the run changed but
//! the cells the run wrote.
//!
//! Time: O(what is kept of the young part, and the young part over 64),
//! for each collection. Space: two bits for each young node while it
//! runs. Instances, levels and the rows of an `Equal` are not collected:
//! the first two are interned paths, and no run makes the third.

use super::Undo;
use luminus_structures::{Id, Marks};

use crate::rules::value::{
    Ap, ApNode, Arguments, Cast, CastNode, Cell, Closure, ClosureNode, Elimination, Environment,
    Flexible, FlexibleNode, Frame, FrameNode, Head, Literal, LiteralNode, Local, LocalNode,
    Magnitude, Neutral, NeutralNode, Origin, Region, Rigid, RigidNode, Suspended, SuspensionNode,
    TupleNode, Value,
};
use luminus_structures::Set;

/// Where the region stood when the run of the machine in work began.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Young {
    closures: usize,
    rigids: usize,
    tuples: usize,
    literals: usize,
    words: usize,
    locals: usize,
    neutrals: usize,
    suspensions: usize,
    flexibles: usize,
    casts: usize,
    aps: usize,
    frames: usize,
    pub(crate) values: usize,
    rows: usize,
    through: usize,
    stuck: usize,
    mentions: usize,
    suspended: usize,
    trail: usize,
}

impl Young {
    /// Where the table of the node of a cell stood.
    pub(crate) fn of<U>(&self, cell: &Cell<U>) -> usize {
        match cell {
            Cell::Unfolded(_) => self.neutrals,
            Cell::Forced(_) => self.suspensions,
            Cell::Solved(_) => self.flexibles,
        }
    }
}

/// What a run wrote into a value older than itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Written<U> {
    Cell(Cell<U>),
    /// A slot of the values of the region.
    Slot(u32),
}

/// Who is shown each name of a value that a node or a root holds, and
/// may write another in its place.
pub(crate) trait Visitor<U> {
    fn value(&mut self, value: &mut Value<U>);
    fn closure(&mut self, closure: &mut Closure);
    fn rigid(&mut self, rigid: &mut Rigid);
    fn local(&mut self, local: &mut Local<U>);
    fn neutral(&mut self, neutral: &mut Neutral<U>);
    fn suspended(&mut self, suspended: &mut Suspended<U>);
    fn flexible(&mut self, flexible: &mut Flexible<U>);
    fn cast(&mut self, cast: &mut Cast<U>);
    fn ap(&mut self, ap: &mut Ap<U>);
    fn arguments(&mut self, arguments: &mut Arguments);
    fn environment(&mut self, environment: &mut Environment);
    /// A frame that is being filled, all `slots` of which are held.
    fn names(&mut self, frame: &mut Frame, slots: u32);
}

fn optional<U, V: Visitor<U> + ?Sized>(value: &mut Option<Value<U>>, visitor: &mut V) {
    if let Some(value) = value {
        visitor.value(value);
    }
}

impl ClosureNode {
    pub(crate) fn each<U, V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        visitor.environment(&mut self.environment);
    }
}

impl RigidNode {
    fn each<U, V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        if let Some(arguments) = &mut self.arguments {
            visitor.arguments(arguments);
        }
    }
}

impl TupleNode {
    fn each<U, V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        visitor.arguments(&mut self.fields);
    }
}

impl<U> LiteralNode<U> {
    fn each<V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        match self {
            Self::Natural { of, .. } => visitor.rigid(of),
            Self::Offset { of, rest, .. } => {
                visitor.rigid(of);
                visitor.value(rest);
            }
            Self::Word { of, .. } => visitor.value(of),
            Self::List { of, items, .. } => {
                visitor.rigid(of);
                visitor.arguments(items);
            }
        }
    }

    /// The magnitude the node holds, where it holds one.
    fn magnitude(&mut self) -> Option<&mut Magnitude> {
        match self {
            Self::Natural { magnitude, .. } | Self::Word { magnitude, .. } => Some(magnitude),
            Self::Offset { by, .. } => Some(by),
            Self::List { repeated, .. } => repeated.as_mut(),
        }
    }
}

impl<U> LocalNode<U> {
    fn each<V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        visitor.value(&mut self.type_);
        optional(&mut self.value, visitor);
        if let Origin::Field { from, .. } = &mut self.origin {
            visitor.value(from);
        }
    }
}

impl Elimination {
    pub(crate) fn each<U, V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        match self {
            Self::Apply(arguments) => visitor.arguments(arguments),
            Self::Match(closure) | Self::Take(closure, _) | Self::Address(closure, _) => {
                visitor.closure(closure);
            }
            Self::Project(_) => {}
        }
    }
}

impl<U> NeutralNode<U> {
    fn each<V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        match &mut self.head {
            Head::Local(local) => visitor.local(local),
            Head::Unknown(flexible) => visitor.flexible(flexible),
            Head::Cast(cast) => visitor.cast(cast),
            Head::Ap(ap) => visitor.ap(ap),
            Head::Member(rigid) => visitor.rigid(rigid),
            Head::Join(closure, _) | Head::Decided(closure) | Head::Unopened(closure) => {
                visitor.closure(closure);
            }
            Head::Definition { .. } => {}
        }
        if let Some(of) = &mut self.of {
            visitor.neutral(of);
        }
        if let Some(elimination) = &mut self.elimination {
            elimination.each(visitor);
        }
        optional(&mut self.unfolded, visitor);
    }
}

impl<U> SuspensionNode<U> {
    fn each<V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        self.closure.each(visitor);
        optional(&mut self.forced, visitor);
    }
}

impl<U> FlexibleNode<U> {
    fn each<V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        visitor.environment(&mut self.environment);
        optional(&mut self.solved, visitor);
    }
}

impl<U> CastNode<U> {
    fn each<V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        visitor.value(&mut self.from);
        visitor.value(&mut self.to);
        visitor.value(&mut self.value);
        optional(&mut self.proof, visitor);
        if let Some(crate::rules::value::Seen::Sized(statement)) = &mut self.seen {
            visitor.value(statement);
        }
    }
}

impl<U> ApNode<U> {
    fn each<V: Visitor<U> + ?Sized>(&mut self, visitor: &mut V) {
        visitor.value(&mut self.family);
        visitor.value(&mut self.left);
        visitor.value(&mut self.right);
        visitor.value(&mut self.proof);
    }
}

/// The marks of each table that holds young nodes.
struct Marked {
    closures: Marks,
    rigids: Marks,
    tuples: Marks,
    literals: Marks,
    locals: Marks,
    neutrals: Marks,
    suspensions: Marks,
    flexibles: Marks,
    casts: Marks,
    aps: Marks,
    frames: Marks,
    values: Marks,
}

impl Default for Marked {
    fn default() -> Self {
        let none = || Marks::new(0, 0);
        Self {
            closures: none(),
            rigids: none(),
            tuples: none(),
            literals: none(),
            locals: none(),
            neutrals: none(),
            suspensions: none(),
            flexibles: none(),
            casts: none(),
            aps: none(),
            frames: none(),
            values: none(),
        }
    }
}

/// The memory a collection works in, which the region keeps from one
/// collection to the next: a collection allocates nothing once the
/// tables stop growing. Allocated afresh, it was about a fifth of the
/// time of a check with a collection at every turn.
pub(crate) struct Collecting<U> {
    marked: Marked,
    work: Vec<Work<U>>,
    seen: Vec<u32>,
    followed: Marks,
    followed_older: Set<u32>,
    way: Vec<Neutral<U>>,
    /// The neutrals of the definitions mentioned in the run.
    mentioned: Vec<Neutral<U>>,
    /// The answers kept through older neutrals.
    older: Vec<Value<U>>,
}

impl<U> Default for Collecting<U> {
    fn default() -> Self {
        Self {
            marked: Marked::default(),
            work: Vec::new(),
            seen: Vec::new(),
            followed: Marks::new(0, 0),
            followed_older: Set::default(),
            way: Vec::new(),
            mentioned: Vec::new(),
            older: Vec::new(),
        }
    }
}

impl Marked {
    fn count(&mut self) {
        for marks in [
            &mut self.closures,
            &mut self.rigids,
            &mut self.tuples,
            &mut self.literals,
            &mut self.locals,
            &mut self.neutrals,
            &mut self.suspensions,
            &mut self.flexibles,
            &mut self.casts,
            &mut self.aps,
            &mut self.frames,
            &mut self.values,
        ] {
            marks.count();
        }
    }
}

/// A young node that is kept and whose fields are still to be read.
enum Work<U> {
    Closure(Closure),
    Rigid(Rigid),
    Tuple(crate::rules::value::Tuple),
    Literal(Literal<U>),
    Local(Local<U>),
    Neutral(Neutral<U>),
    Suspended(Suspended<U>),
    Flexible(Flexible<U>),
    Cast(Cast<U>),
    Ap(Ap<U>),
    Frame(Frame),
    Slot(u32),
}

/// The walk that keeps: it marks what the roots reach, writes the value
/// of a forced suspension in its place, and gives a neutral whose steps
/// end at a value that value for its cell.
struct Marker<'r, U> {
    region: &'r mut Region<U>,
    marked: Marked,
    work: Vec<Work<U>>,
    /// How many slots of each young frame are kept so far.
    seen: Vec<u32>,
    /// The young neutrals whose steps were followed already.
    followed: Marks,
    /// The older ones.
    followed_older: Set<u32>,
    /// The neutrals on the way of the steps being followed.
    way: Vec<Neutral<U>>,
    /// Whether an answer was kept through a neutral during the run.
    through: bool,
}

macro_rules! keep {
    ($self:ident, $marks:ident, $work:ident, $handle:expr) => {
        if $self.marked.$marks.mark($handle.0.index()) {
            $self.work.push(Work::$work($handle));
        }
    };
}

impl<U: Copy + Eq + std::hash::Hash> Marker<'_, U> {
    /// The value a value stands for: what a forced suspension came to.
    fn forced(&self, mut value: Value<U>) -> Value<U> {
        while let Value::Suspended(suspended) = value
            && let Some(forced) = self.region.suspensions[suspended.0].forced
        {
            value = forced;
        }
        value
    }

    fn slot(&mut self, slot: u32) {
        if self.marked.values.mark(slot as usize) {
            self.work.push(Work::Slot(slot));
        }
    }

    /// Keeps the first `visible` slots of a frame.
    fn frame(&mut self, frame: Frame, visible: u32) {
        let index = frame.0.index();
        let Some(young) = index.checked_sub(self.marked.frames.base()) else {
            return;
        };
        if self.marked.frames.mark(index) {
            self.work.push(Work::Frame(frame));
        }
        let seen = self.seen[young];
        if visible > seen {
            self.seen[young] = visible;
            let start = self.region.frames[frame.0].start;
            for slot in start + seen..start + visible {
                self.slot(slot);
            }
        }
    }

    /// Follows the steps of a neutral: where they end at a value that
    /// is no neutral, each neutral on the way has that value for its
    /// cell. Each neutral is followed once in a collection.
    fn follow(&mut self, first: Neutral<U>) {
        self.way.clear();
        let mut at = first;
        let weak = loop {
            let index = at.0.index();
            let again = if index >= self.followed.base() {
                !self.followed.mark(index)
            } else {
                !self.followed_older.insert(index as u32)
            };
            let node = self.region.neutrals[at.0];
            if node.compared || self.region.rests(node.head) {
                break None;
            }
            let Some(cell) = node.unfolded else {
                break None;
            };
            match self.forced(cell) {
                Value::Neutral(next) if !again => {
                    self.way.push(at);
                    at = next;
                }
                weak if crate::rules::evaluate::is_whole(weak) => break Some(weak),
                _ => break None,
            }
        };
        let Some(mut weak) = weak else {
            return;
        };
        if self.way.is_empty() {
            return;
        }
        for index in 0..self.way.len() {
            let neutral = self.way[index];
            self.region.give_weak_head(neutral, weak);
        }
        self.value(&mut weak);
    }

    /// Reads the fields of each kept node until none is left.
    fn drain(&mut self) {
        while let Some(work) = self.work.pop() {
            match work {
                Work::Closure(closure) => {
                    let mut node = self.region.closures[closure.0];
                    node.each(self);
                    self.region.closures.undone(&Undo(()))[closure.0] = node;
                }
                Work::Rigid(rigid) => {
                    let mut node = self.region.rigids[rigid.0];
                    node.each(self);
                    self.region.rigids.undone(&Undo(()))[rigid.0] = node;
                }
                Work::Tuple(tuple) => {
                    let mut node = self.region.tuples[tuple.0];
                    node.each(self);
                    self.region.tuples.undone(&Undo(()))[tuple.0] = node;
                }
                Work::Literal(literal) => {
                    let mut node = self.region.literals[literal.0];
                    node.each(self);
                    self.region.literals.undone(&Undo(()))[literal.0] = node;
                }
                Work::Local(local) => {
                    let mut node = self.region.locals[local.0];
                    node.each(self);
                    self.region.locals.0[local.0] = node;
                }
                Work::Neutral(neutral) => self.read_neutral(neutral),
                Work::Suspended(suspended) => {
                    let mut node = self.region.suspensions[suspended.0];
                    node.each(self);
                    self.region.suspensions.undone(&Undo(()))[suspended.0] = node;
                }
                Work::Flexible(flexible) => {
                    let mut node = self.region.flexibles[flexible.0];
                    node.each(self);
                    self.region.flexibles.undone(&Undo(()))[flexible.0] = node;
                }
                Work::Cast(cast) => {
                    let mut node = self.region.casts[cast.0];
                    node.each(self);
                    self.region.casts.undone(&Undo(()))[cast.0] = node;
                }
                Work::Ap(ap) => {
                    let mut node = self.region.aps[ap.0];
                    node.each(self);
                    self.region.aps.undone(&Undo(()))[ap.0] = node;
                }
                Work::Frame(frame) => {
                    let mut parent = self.region.frames[frame.0].parent;
                    self.environment(&mut parent);
                }
                Work::Slot(slot) => {
                    let mut value = self.region.values[slot as usize];
                    optional(&mut value, self);
                    self.region.values[slot as usize] = value;
                }
            }
        }
    }

    /// The fields of a neutral, its cell first given the weak head its
    /// steps end at, and the answer kept through it.
    fn read_neutral(&mut self, neutral: Neutral<U>) {
        self.follow(neutral);
        let mut node = self.region.neutrals[neutral.0];
        node.each(self);
        self.region.neutrals.undone(&Undo(()))[neutral.0] = node;
        if self.through
            && let Some(mut answer) = self.region.through.get(neutral)
        {
            self.value(&mut answer);
        }
    }

    /// What a run wrote into an older value.
    fn written(&mut self, written: Written<U>) {
        match written {
            Written::Cell(Cell::Unfolded(neutral)) => self.read_neutral(neutral),
            Written::Cell(Cell::Forced(suspended)) => {
                let mut forced = self.region.suspensions[suspended.0].forced;
                optional(&mut forced, self);
                self.region.suspensions.undone(&Undo(()))[suspended.0].forced = forced;
            }
            Written::Cell(Cell::Solved(flexible)) => {
                let mut solved = self.region.flexibles[flexible.0].solved;
                optional(&mut solved, self);
                self.region.flexibles.undone(&Undo(()))[flexible.0].solved = solved;
            }
            Written::Slot(slot) => {
                let mut value = self.region.values[slot as usize];
                optional(&mut value, self);
                self.region.values[slot as usize] = value;
            }
        }
    }
}

impl<U: Copy + Eq + std::hash::Hash> Visitor<U> for Marker<'_, U> {
    fn value(&mut self, value: &mut Value<U>) {
        *value = self.forced(*value);
        match *value {
            Value::FunctionType(closure) | Value::Function(closure) | Value::TupleType(closure) => {
                keep!(self, closures, Closure, closure);
            }
            Value::Rigid(rigid) => keep!(self, rigids, Rigid, rigid),
            Value::Tuple(tuple) => keep!(self, tuples, Tuple, tuple),
            Value::Literal(literal) => keep!(self, literals, Literal, literal),
            Value::Local(local) => keep!(self, locals, Local, local),
            Value::Unknown(flexible) => keep!(self, flexibles, Flexible, flexible),
            Value::Neutral(neutral) => keep!(self, neutrals, Neutral, neutral),
            Value::Suspended(suspended) => keep!(self, suspensions, Suspended, suspended),
            Value::Sort(..) | Value::Over(_) => {}
        }
    }

    fn closure(&mut self, closure: &mut Closure) {
        keep!(self, closures, Closure, *closure);
    }

    fn rigid(&mut self, rigid: &mut Rigid) {
        keep!(self, rigids, Rigid, *rigid);
    }

    fn local(&mut self, local: &mut Local<U>) {
        keep!(self, locals, Local, *local);
    }

    fn neutral(&mut self, neutral: &mut Neutral<U>) {
        keep!(self, neutrals, Neutral, *neutral);
    }

    fn suspended(&mut self, suspended: &mut Suspended<U>) {
        keep!(self, suspensions, Suspended, *suspended);
    }

    fn flexible(&mut self, flexible: &mut Flexible<U>) {
        keep!(self, flexibles, Flexible, *flexible);
    }

    fn cast(&mut self, cast: &mut Cast<U>) {
        keep!(self, casts, Cast, *cast);
    }

    fn ap(&mut self, ap: &mut Ap<U>) {
        keep!(self, aps, Ap, *ap);
    }

    fn arguments(&mut self, arguments: &mut Arguments) {
        for slot in arguments.start..arguments.start + arguments.count {
            self.slot(slot);
        }
    }

    fn environment(&mut self, environment: &mut Environment) {
        if let Some(frame) = environment.frame {
            self.frame(frame, environment.visible);
        }
    }

    fn names(&mut self, frame: &mut Frame, slots: u32) {
        self.frame(*frame, slots);
    }
}

/// The walk that checks, in a build with assertions: nothing kept names
/// a young value that is dropped.
struct Kept<'m>(&'m Marked);

impl Kept<'_> {
    fn holds<T>(marks: &Marks, id: Id<T>) {
        assert!(
            marks.is_marked(id.index()),
            "a kept value names one dropped"
        );
    }
}

impl<U> Visitor<U> for Kept<'_> {
    fn value(&mut self, value: &mut Value<U>) {
        match value {
            Value::FunctionType(closure) | Value::Function(closure) | Value::TupleType(closure) => {
                Self::holds(&self.0.closures, closure.0);
            }
            Value::Rigid(rigid) => Self::holds(&self.0.rigids, rigid.0),
            Value::Tuple(tuple) => Self::holds(&self.0.tuples, tuple.0),
            Value::Literal(literal) => Self::holds(&self.0.literals, literal.0),
            Value::Local(local) => Self::holds(&self.0.locals, local.0),
            Value::Unknown(flexible) => Self::holds(&self.0.flexibles, flexible.0),
            Value::Neutral(neutral) => Self::holds(&self.0.neutrals, neutral.0),
            Value::Suspended(suspended) => Self::holds(&self.0.suspensions, suspended.0),
            Value::Sort(..) | Value::Over(_) => {}
        }
    }

    fn closure(&mut self, closure: &mut Closure) {
        Self::holds(&self.0.closures, closure.0);
    }

    fn rigid(&mut self, rigid: &mut Rigid) {
        Self::holds(&self.0.rigids, rigid.0);
    }

    fn local(&mut self, local: &mut Local<U>) {
        Self::holds(&self.0.locals, local.0);
    }

    fn neutral(&mut self, neutral: &mut Neutral<U>) {
        Self::holds(&self.0.neutrals, neutral.0);
    }

    fn suspended(&mut self, suspended: &mut Suspended<U>) {
        Self::holds(&self.0.suspensions, suspended.0);
    }

    fn flexible(&mut self, flexible: &mut Flexible<U>) {
        Self::holds(&self.0.flexibles, flexible.0);
    }

    fn cast(&mut self, cast: &mut Cast<U>) {
        Self::holds(&self.0.casts, cast.0);
    }

    fn ap(&mut self, ap: &mut Ap<U>) {
        Self::holds(&self.0.aps, ap.0);
    }

    fn arguments(&mut self, arguments: &mut Arguments) {
        for slot in arguments.start..arguments.start + arguments.count {
            assert!(
                self.0.values.is_marked(slot as usize),
                "a kept run has a slot dropped"
            );
        }
    }

    fn environment(&mut self, environment: &mut Environment) {
        if let Some(frame) = environment.frame {
            Self::holds(&self.0.frames, frame.0);
        }
    }

    fn names(&mut self, frame: &mut Frame, _slots: u32) {
        Self::holds(&self.0.frames, frame.0);
    }
}

/// The walk that renames: each name of a young value becomes the name
/// the value has once the kept ones slid down.
struct Mover<'m>(&'m Marked);

fn moved<T>(marks: &Marks, id: &mut Id<T>) {
    *id = Id::from_index(marks.moved(id.index()));
}

impl<U> Visitor<U> for Mover<'_> {
    fn value(&mut self, value: &mut Value<U>) {
        match value {
            Value::FunctionType(closure) | Value::Function(closure) | Value::TupleType(closure) => {
                moved(&self.0.closures, &mut closure.0);
            }
            Value::Rigid(rigid) => moved(&self.0.rigids, &mut rigid.0),
            Value::Tuple(tuple) => moved(&self.0.tuples, &mut tuple.0),
            Value::Literal(literal) => moved(&self.0.literals, &mut literal.0),
            Value::Local(local) => moved(&self.0.locals, &mut local.0),
            Value::Unknown(flexible) => moved(&self.0.flexibles, &mut flexible.0),
            Value::Neutral(neutral) => moved(&self.0.neutrals, &mut neutral.0),
            Value::Suspended(suspended) => moved(&self.0.suspensions, &mut suspended.0),
            Value::Sort(..) | Value::Over(_) => {}
        }
    }

    fn closure(&mut self, closure: &mut Closure) {
        moved(&self.0.closures, &mut closure.0);
    }

    fn rigid(&mut self, rigid: &mut Rigid) {
        moved(&self.0.rigids, &mut rigid.0);
    }

    fn local(&mut self, local: &mut Local<U>) {
        moved(&self.0.locals, &mut local.0);
    }

    fn neutral(&mut self, neutral: &mut Neutral<U>) {
        moved(&self.0.neutrals, &mut neutral.0);
    }

    fn suspended(&mut self, suspended: &mut Suspended<U>) {
        moved(&self.0.suspensions, &mut suspended.0);
    }

    fn flexible(&mut self, flexible: &mut Flexible<U>) {
        moved(&self.0.flexibles, &mut flexible.0);
    }

    fn cast(&mut self, cast: &mut Cast<U>) {
        moved(&self.0.casts, &mut cast.0);
    }

    fn ap(&mut self, ap: &mut Ap<U>) {
        moved(&self.0.aps, &mut ap.0);
    }

    fn arguments(&mut self, arguments: &mut Arguments) {
        arguments.start = self.0.values.moved(arguments.start as usize) as u32;
    }

    fn environment(&mut self, environment: &mut Environment) {
        if let Some(frame) = &mut environment.frame {
            moved(&self.0.frames, &mut frame.0);
        }
    }

    fn names(&mut self, frame: &mut Frame, _slots: u32) {
        moved(&self.0.frames, &mut frame.0);
    }
}

impl<U: Copy + Eq + Ord + std::hash::Hash> Region<U> {
    /// Says that the outermost run of the machine begins: what is made
    /// from here on is young.
    pub(crate) fn run_begins(&mut self) {
        self.written.undone(&Undo(())).clear();
        self.young = Some(Young {
            closures: self.closures.len(),
            rigids: self.rigids.len(),
            tuples: self.tuples.len(),
            literals: self.literals.len(),
            words: self.words.len(),
            locals: self.locals.len(),
            neutrals: self.neutrals.len(),
            suspensions: self.suspensions.len(),
            flexibles: self.flexibles.len(),
            casts: self.casts.len(),
            aps: self.aps.len(),
            frames: self.frames.len(),
            values: self.values.len(),
            rows: self.rows.len(),
            through: self.through.len(),
            stuck: self.stuck.len(),
            mentions: self.mentions.len(),
            suspended: self.suspended.len(),
            trail: self.trail.len(),
        });
    }

    /// Says that the run ended: what it left is as old as the rest.
    pub(crate) fn run_ends(&mut self) {
        self.young = None;
        self.written.undone(&Undo(())).clear();
    }

    /// How many nodes and slots the run in work made and still holds.
    pub(crate) fn young_nodes(&self) -> usize {
        let Some(young) = &self.young else {
            return 0;
        };
        (self.closures.len() - young.closures)
            + (self.rigids.len() - young.rigids)
            + (self.tuples.len() - young.tuples)
            + (self.literals.len() - young.literals)
            + (self.locals.len() - young.locals)
            + (self.neutrals.len() - young.neutrals)
            + (self.suspensions.len() - young.suspensions)
            + (self.flexibles.len() - young.flexibles)
            + (self.casts.len() - young.casts)
            + (self.aps.len() - young.aps)
            + (self.frames.len() - young.frames)
            + (self.values.len() - young.values)
    }

    /// The bytes of the values the region holds. O(1).
    #[must_use]
    pub fn bytes(&self) -> usize {
        self.closures.len() * size_of::<ClosureNode>()
            + self.rigids.len() * size_of::<RigidNode>()
            + self.tuples.len() * size_of::<TupleNode>()
            + self.literals.len() * size_of::<LiteralNode<U>>()
            + self.words.len() * size_of::<u32>()
            + self.locals.len() * size_of::<LocalNode<U>>()
            + self.neutrals.len() * size_of::<NeutralNode<U>>()
            + self.suspensions.len() * size_of::<SuspensionNode<U>>()
            + self.flexibles.len() * size_of::<FlexibleNode<U>>()
            + self.casts.len() * size_of::<CastNode<U>>()
            + self.aps.len() * size_of::<ApNode<U>>()
            + self.frames.len() * size_of::<FrameNode>()
            + self.values.len() * size_of::<Option<Value<U>>>()
            + self.instances.len() * size_of::<crate::rules::value::InstanceNode>()
            + (self.through.len() + self.stuck.len()) * 32
    }

    /// Asserts what marking leaves: every root, every cell a run wrote
    /// and every kept young node names only values that are kept.
    fn check_kept(&mut self, marked: &Marked, roots: &mut dyn FnMut(&mut dyn Visitor<U>)) {
        let kept = &mut Kept(marked);
        roots(kept);
        for at in 0..self.written.len() {
            match self.written[at] {
                Written::Cell(Cell::Unfolded(neutral)) => {
                    optional(
                        &mut self.neutrals.undone(&Undo(()))[neutral.0].unfolded,
                        kept,
                    );
                }
                Written::Cell(Cell::Forced(suspended)) => {
                    optional(
                        &mut self.suspensions.undone(&Undo(()))[suspended.0].forced,
                        kept,
                    );
                }
                Written::Cell(Cell::Solved(flexible)) => {
                    optional(
                        &mut self.flexibles.undone(&Undo(()))[flexible.0].solved,
                        kept,
                    );
                }
                Written::Slot(slot) => optional(&mut self.values[slot as usize], kept),
            }
        }
        macro_rules! table {
            ($table:ident) => {
                for index in marked.$table.base()..self.$table.len() {
                    if marked.$table.is_marked(index) {
                        let mut node = self.$table[Id::from_index(index)];
                        node.each::<U, _>(kept);
                    }
                }
            };
        }
        table!(closures);
        table!(rigids);
        table!(tuples);
        macro_rules! of_unknowns {
            ($table:ident) => {
                for index in marked.$table.base()..self.$table.len() {
                    if marked.$table.is_marked(index) {
                        let mut node = self.$table[Id::from_index(index)];
                        node.each(kept);
                    }
                }
            };
        }
        of_unknowns!(literals);
        of_unknowns!(locals);
        of_unknowns!(neutrals);
        of_unknowns!(suspensions);
        of_unknowns!(flexibles);
        of_unknowns!(casts);
        of_unknowns!(aps);
        for index in marked.frames.base()..self.frames.len() {
            if marked.frames.is_marked(index) {
                let mut parent = self.frames[Id::from_index(index)].parent;
                Visitor::<U>::environment(kept, &mut parent);
            }
        }
        for (slot, &value) in self.values.iter().enumerate().skip(marked.values.base()) {
            if marked.values.is_marked(slot) {
                let mut value = value;
                optional(&mut value, kept);
            }
        }
    }

    /// Drops what the run in work made that nothing reaches, and slides
    /// the rest down. `roots` shows a visitor each value the machine
    /// holds, and is asked twice: to keep, then to rename.
    pub(crate) fn collect(&mut self, roots: &mut dyn FnMut(&mut dyn Visitor<U>)) {
        let Some(young) = self.young else {
            return;
        };
        // No run makes a row of an `Equal`: were one made, it would hold
        // young values this walk does not read.
        if self.rows.len() != young.rows {
            return;
        }
        let Collecting {
            mut marked,
            work,
            mut seen,
            mut followed,
            mut followed_older,
            way,
            mut mentioned,
            mut older,
        } = self.collecting.take().unwrap_or_default();
        marked.closures.reset(young.closures, self.closures.len());
        marked.rigids.reset(young.rigids, self.rigids.len());
        marked.tuples.reset(young.tuples, self.tuples.len());
        marked.literals.reset(young.literals, self.literals.len());
        marked.locals.reset(young.locals, self.locals.len());
        marked.neutrals.reset(young.neutrals, self.neutrals.len());
        marked
            .suspensions
            .reset(young.suspensions, self.suspensions.len());
        marked
            .flexibles
            .reset(young.flexibles, self.flexibles.len());
        marked.casts.reset(young.casts, self.casts.len());
        marked.aps.reset(young.aps, self.aps.len());
        marked.frames.reset(young.frames, self.frames.len());
        marked.values.reset(young.values, self.values.len());
        seen.clear();
        seen.resize(self.frames.len() - young.frames, 0);
        followed.reset(young.neutrals, self.neutrals.len());
        followed_older.clear();
        let mut marker = Marker {
            seen,
            followed,
            followed_older,
            way,
            through: self.through.len() > young.through,
            region: self,
            marked,
            work,
        };
        roots(&mut marker);
        // A definition mentioned in the run is one neutral from then on.
        mentioned.clear();
        mentioned.extend(
            marker
                .region
                .mentions
                .since(young.mentions)
                .map(|(_, neutral)| neutral),
        );
        for neutral in &mut mentioned {
            marker.neutral(neutral);
        }
        // An answer kept through an older neutral.
        older.clear();
        older.extend(
            marker
                .region
                .through
                .since(young.through)
                .filter(|(neutral, _)| neutral.0.index() < young.neutrals)
                .map(|(_, answer)| answer),
        );
        for answer in &mut older {
            marker.value(answer);
        }
        marker.drain();
        // A cell given a weak head on the way is written too, so the
        // list is read as it grows.
        let mut at = 0;
        while at < marker.region.written.len() {
            let written = marker.region.written[at];
            marker.written(written);
            marker.drain();
            at += 1;
        }
        let Marker {
            mut marked,
            work,
            mut way,
            seen,
            followed,
            followed_older,
            ..
        } = marker;
        way.clear();
        // A cell written twice is renamed once.
        self.written.undone(&Undo(())).sort_unstable();
        self.written.undone(&Undo(())).dedup();
        if cfg!(debug_assertions) {
            self.check_kept(&marked, roots);
        }
        marked.count();
        let mover = &mut Mover(&marked);

        // The answers and the trail name a neutral only while it is
        // kept.
        let suspensions = &self.suspensions;
        self.through
            .undone(&Undo(()))
            .keep_since(young.through, |mut neutral, mut answer| {
                if !marked.neutrals.is_marked(neutral.0.index()) {
                    return None;
                }
                while let Value::Suspended(suspended) = answer
                    && let Some(forced) = suspensions[suspended.0].forced
                {
                    answer = forced;
                }
                Visitor::<U>::neutral(mover, &mut neutral);
                mover.value(&mut answer);
                Some((neutral, answer))
            });
        self.stuck
            .undone(&Undo(()))
            .keep_since(young.stuck, |mut neutral, found| {
                if !marked.neutrals.is_marked(neutral.0.index()) {
                    return None;
                }
                Visitor::<U>::neutral(mover, &mut neutral);
                Some((neutral, found))
            });
        // A suspension the run made moves or goes: it is made again where
        // its term is read again.
        self.suspended.undone(&Undo(())).truncate(young.suspended);
        self.mentions
            .undone(&Undo(()))
            .keep_since(young.mentions, |key, mut neutral| {
                Visitor::<U>::neutral(mover, &mut neutral);
                Some((key, neutral))
            });
        let noted = young.trail.min(self.trail.len());
        let mut kept = noted;
        for at in noted..self.trail.len() {
            let cell = match self.trail[at] {
                Cell::Unfolded(mut neutral) if marked.neutrals.is_marked(neutral.0.index()) => {
                    Visitor::<U>::neutral(mover, &mut neutral);
                    Cell::Unfolded(neutral)
                }
                Cell::Forced(mut suspended)
                    if marked.suspensions.is_marked(suspended.0.index()) =>
                {
                    Visitor::<U>::suspended(mover, &mut suspended);
                    Cell::Forced(suspended)
                }
                Cell::Solved(mut flexible) if marked.flexibles.is_marked(flexible.0.index()) => {
                    Visitor::<U>::flexible(mover, &mut flexible);
                    Cell::Solved(flexible)
                }
                _ => continue,
            };
            self.trail.undone(&Undo(()))[kept] = cell;
            kept += 1;
        }
        self.trail.undone(&Undo(())).truncate(kept);

        // The cells of older values, which stay where they are.
        for at in 0..self.written.len() {
            match self.written[at] {
                Written::Cell(Cell::Unfolded(neutral)) => {
                    optional(
                        &mut self.neutrals.undone(&Undo(()))[neutral.0].unfolded,
                        mover,
                    );
                }
                Written::Cell(Cell::Forced(suspended)) => {
                    optional(
                        &mut self.suspensions.undone(&Undo(()))[suspended.0].forced,
                        mover,
                    );
                }
                Written::Cell(Cell::Solved(flexible)) => {
                    optional(
                        &mut self.flexibles.undone(&Undo(()))[flexible.0].solved,
                        mover,
                    );
                }
                Written::Slot(slot) => optional(&mut self.values[slot as usize], mover),
            }
        }
        roots(mover);

        self.closures
            .undone(&Undo(()))
            .keep(&marked.closures, |node| node.each::<U, _>(mover));
        self.rigids
            .undone(&Undo(()))
            .keep(&marked.rigids, |node| node.each::<U, _>(mover));
        self.tuples
            .undone(&Undo(()))
            .keep(&marked.tuples, |node| node.each::<U, _>(mover));
        // The words of a young number follow its node: no two nodes
        // share words and each wrote its own after those before it, so
        // the kept ones slide down in the order of their nodes.
        let (words, mut to) = (&mut self.words, young.words);
        self.literals
            .undone(&Undo(()))
            .keep(&marked.literals, |node| {
                node.each(mover);
                if let Some(Magnitude::Large { start, length }) = node.magnitude() {
                    let from = *start as usize;
                    if from >= young.words {
                        words
                            .undone(&Undo(()))
                            .copy_within(from..from + *length as usize, to);
                        *start = to as u32;
                        to += *length as usize;
                    }
                }
            });
        words.undone(&Undo(())).truncate(to);
        self.locals.0.keep(&marked.locals, |node| node.each(mover));
        self.neutrals
            .undone(&Undo(()))
            .keep(&marked.neutrals, |node| node.each(mover));
        self.suspensions
            .undone(&Undo(()))
            .keep(&marked.suspensions, |node| node.each(mover));
        self.flexibles
            .undone(&Undo(()))
            .keep(&marked.flexibles, |node| node.each(mover));
        self.casts
            .undone(&Undo(()))
            .keep(&marked.casts, |node| node.each(mover));
        self.aps
            .undone(&Undo(()))
            .keep(&marked.aps, |node| node.each(mover));
        self.frames.undone(&Undo(())).keep(&marked.frames, |node| {
            Visitor::<U>::environment(mover, &mut node.parent);
            node.start = marked.values.moved(node.start as usize) as u32;
        });
        let mut to = young.values;
        for from in young.values..self.values.len() {
            if marked.values.is_marked(from) {
                let mut value = self.values[from];
                optional(&mut value, mover);
                self.values[to] = value;
                to += 1;
            }
        }
        self.values.truncate(to);
        self.collecting = Some(Collecting {
            marked,
            work,
            seen,
            followed,
            followed_older,
            way,
            mentioned,
            older,
        });
    }
}
