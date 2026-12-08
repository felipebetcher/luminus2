//! The collection of what a run of the machine made and nothing reaches.
//!
//! **Young and old.** The region notes where it stood when the
//! outermost run of the machine began (`Young`). What is older never
//! moves and is not freed before its check ends: the rules outside the
//! machine hold such values by index, in frames of Rust nobody can
//! walk. What the run made is young, and is held only by what a
//! collection is shown:
//!
//! - the control and the stack of the machine (`machine.rs`), which are
//!   the only place a run holds a value between two of its turns;
//! - the cells and the slots of older values that the run wrote
//!   (`Collection::written`), the store list of Appel, "Simple generational
//!   garbage collection and fast allocation", 1989;
//! - the value of each member mentioned during the run
//!   (`Nodes::mentions`);
//! - the answers kept during the run, `through` and `stuck`, each kept
//!   only while the neutral it is about is alive, and the entries of the
//!   trail and of the cells that went past a variable
//!   (`Readings::passed_cells`), likewise.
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
//!   (`machine.rs`, `Pending::Opening`) and, for the neutrals that led
//!   there, here. The steps between are a shortcut of conversion and
//!   what a rule of computation reads of a value that still waits
//!   (`rules_of_computation.rs`); neither reads them once the weak head is a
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
//! and its lines in `Marker` and in `Collection::collect`. A new answer the
//! machine keeps during a run is asked again in `Collection::collect`. A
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
//!
//! tidy(tests_variant ValueForm): the crate of values, whose machine reads each kind of value it
//! computes

use crate::value::ValueForm;
use luminus_structures::{Id, Marks};

use crate::answers::{KeptAnswers, YoungAnswers};
use crate::cells::{Cell, Cells};
use crate::nodes::tables::Nodes;
use crate::readings::Readings;
use crate::value::{
    Ap, ApNode, Arguments, Cast, CastNode, Closure, ClosureNode, Constructed, ConstructedNode,
    Elimination, Environment, Flexible, FlexibleNode, Frame, Head, ListItems, Literal, LiteralNode,
    Local, LocalNode, Magnitude, Neutral, NeutralNode, Origin, Rigid, RigidNode, Suspended,
    SuspensionNode, TupleNode, Value,
};
use luminus_structures::Set;

/// Where the region stood when the run of the machine in work began.
#[derive(Clone, Copy, Debug)]
struct Young {
    closures: usize,
    rigids: usize,
    tuples: usize,
    constructeds: usize,
    literals: usize,
    words: usize,
    locals: usize,
    neutrals: usize,
    suspensions: usize,
    flexibles: usize,
    casts: usize,
    aps: usize,
    frames: usize,
    values: usize,
    rows: usize,
    answers: YoungAnswers,
    mentions: usize,
    suspended: usize,
    trail: usize,
    passed_cells: usize,
}

impl Young {
    /// Where the table of the node of a cell stood.
    #[inline]
    fn of(&self, cell: &Cell) -> usize {
        match cell {
            Cell::Unfolded(_) => self.neutrals,
            Cell::Forced(_) => self.suspensions,
            Cell::Solved(_) => self.flexibles,
        }
    }
}

/// The run of the machine in work, what it wrote into older values, and
/// the memory of the last collection.
pub(crate) struct Collection {
    /// Where the region stood when the run of the machine in work
    /// began; none between two runs.
    young: Option<Young>,
    /// The cells and the slots of values older than the run in work
    /// that the run wrote: what is older reaches what the run made only
    /// through these.
    written: Vec<Written>,
    /// The memory of the last collection, for the next; none while one
    /// is in work, or before the first.
    collecting: Option<Collecting>,
}

/// Where the run stood at a mark (`Collection::mark`).
pub(crate) struct CollectionMark {
    young: Option<Young>,
    written: usize,
}

/// A mark taken inside a run and taken back stands in that run again:
/// what it wrote since is no longer written.
impl luminus_structures::Part for Collection {
    type Mark = CollectionMark;

    fn mark(&mut self) -> CollectionMark {
        let Self {
            young,
            written,
            // The memory of a collection holds no value.
            collecting: _,
        } = self;
        CollectionMark {
            young: *young,
            written: written.len(),
        }
    }

    fn keep(&mut self, _: CollectionMark) {}

    fn back(&mut self, mark: CollectionMark) {
        self.written.truncate(mark.written);
        self.young = mark.young;
    }
}

impl Collection {
    pub(crate) fn new() -> Self {
        Self {
            young: None,
            written: Vec::new(),
            collecting: None,
        }
    }

    /// No run is in work. The memory of the last collection is kept.
    pub(crate) fn clear(&mut self) {
        self.young = None;
        self.written.clear();
    }

    /// Notes a cell written: where its node is older than the run in
    /// work, a collection finds what it holds through it. O(1).
    #[inline]
    pub(crate) fn wrote_cell(&mut self, cell: Cell) {
        if let Some(young) = &self.young
            && cell.index() < young.of(&cell)
        {
            self.written.push(Written::Cell(cell));
        }
    }

    /// Notes a slot of the values written, as `wrote_cell`. O(1).
    #[inline]
    pub(crate) fn wrote_slot(&mut self, index: u32) {
        if let Some(young) = &self.young
            && (index as usize) < young.values
        {
            self.written.push(Written::Slot(index));
        }
    }
}

/// What a run wrote into a value older than itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Written {
    Cell(Cell),
    /// A slot of the values of the region.
    Slot(u32),
}

/// Who is shown each name of a value that a node or a root holds, and
/// may write another in its place.
pub(crate) trait Visitor {
    fn value(&mut self, value: &mut Value);
    fn closure(&mut self, closure: &mut Closure);
    fn rigid(&mut self, rigid: &mut Rigid);
    fn local(&mut self, local: &mut Local);
    fn neutral(&mut self, neutral: &mut Neutral);
    fn suspended(&mut self, suspended: &mut Suspended);
    fn flexible(&mut self, flexible: &mut Flexible);
    fn cast(&mut self, cast: &mut Cast);
    fn ap(&mut self, ap: &mut Ap);
    fn arguments(&mut self, arguments: &mut Arguments);
    fn environment(&mut self, environment: &mut Environment);
    /// A frame that is being filled, all `slots` of which are held.
    fn names(&mut self, frame: &mut Frame, slots: u32);
}

fn optional<V: Visitor + ?Sized>(value: &mut Option<Value>, visitor: &mut V) {
    if let Some(value) = value {
        visitor.value(value);
    }
}

impl ClosureNode {
    #[inline]
    pub(crate) fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        visitor.environment(&mut self.environment);
    }
}

impl RigidNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        if let Some(arguments) = &mut self.arguments {
            visitor.arguments(arguments);
        }
    }
}

impl TupleNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        visitor.arguments(&mut self.fields);
    }
}

impl ConstructedNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        visitor.arguments(&mut self.arguments);
    }
}

impl LiteralNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        match self {
            Self::Natural { of, .. } => visitor.rigid(of),
            Self::Offset { of, rest, .. } => {
                visitor.rigid(of);
                visitor.value(rest);
            }
            Self::Word { of, .. } => visitor.value(of),
            Self::List { of, items } => {
                visitor.rigid(of);
                match items {
                    ListItems::Each(items) => visitor.arguments(items),
                    ListItems::Repeated { item, .. } => visitor.value(item),
                }
            }
        }
    }

    /// The magnitude the node holds, where it holds one.
    fn magnitude(&mut self) -> Option<&mut Magnitude> {
        match self {
            Self::Natural { magnitude, .. } | Self::Word { magnitude, .. } => Some(magnitude),
            Self::Offset { by, .. } => Some(by),
            Self::List {
                items: ListItems::Repeated { count, .. },
                ..
            } => Some(count),
            Self::List {
                items: ListItems::Each(_),
                ..
            } => None,
        }
    }
}

impl LocalNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        visitor.value(&mut self.type_);
        optional(&mut self.value, visitor);
        if let Origin::Field { from, .. } = &mut self.origin {
            visitor.value(from);
        }
    }
}

impl Elimination {
    pub(crate) fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        match self {
            Self::Apply(arguments) => visitor.arguments(arguments),
            Self::Case(closure, _) => visitor.closure(closure),
            Self::Address(closure, addressed) => {
                visitor.closure(closure);
                if let crate::value::Addressed::View(arguments) = addressed {
                    visitor.arguments(arguments);
                }
            }
            Self::Project(_) => {}
        }
    }
}

impl NeutralNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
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

impl SuspensionNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        self.closure.each(visitor);
        optional(&mut self.forced, visitor);
    }
}

impl FlexibleNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        visitor.environment(&mut self.environment);
        optional(&mut self.solved, visitor);
    }
}

impl CastNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
        visitor.value(&mut self.from);
        visitor.value(&mut self.to);
        visitor.value(&mut self.value);
        match &mut self.proof {
            Some(crate::value::CastProof::Given(proof)) => visitor.value(proof),
            Some(crate::value::CastProof::OfRow { fields, given, .. }) => {
                visitor.closure(fields);
                visitor.arguments(given);
            }
            None => {}
        }
        if let Some(crate::value::Seen::Sized(statement)) = &mut self.seen {
            visitor.value(statement);
        }
    }
}

impl ApNode {
    fn each<V: Visitor + ?Sized>(&mut self, visitor: &mut V) {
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
    constructeds: Marks,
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
            constructeds: none(),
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
struct Collecting {
    marked: Marked,
    work: Vec<Work>,
    seen: Vec<u32>,
    followed: Marks,
    followed_older: Set<u32>,
    way: Vec<Neutral>,
    /// The values of the members mentioned in the run.
    mentioned: Vec<Value>,
    /// The answers kept through older neutrals.
    older: Vec<Value>,
}

impl Default for Collecting {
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
            &mut self.constructeds,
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
enum Work {
    Closure(Closure),
    Rigid(Rigid),
    Tuple(crate::value::Tuple),
    Constructed(Constructed),
    Literal(Literal),
    Local(Local),
    Neutral(Neutral),
    Suspended(Suspended),
    Flexible(Flexible),
    Cast(Cast),
    Ap(Ap),
    Frame(Frame),
    Slot(u32),
}

/// The walk that keeps: it marks what the roots reach, writes the value
/// of a forced suspension in its place, and gives a neutral whose steps
/// end at a value that value for its cell.
struct Marker<'r> {
    nodes: &'r mut Nodes,
    answers: &'r KeptAnswers,
    cells: &'r mut Cells,
    readings: &'r Readings,
    collection: &'r mut Collection,
    marked: Marked,
    work: Vec<Work>,
    /// How many slots of each young frame are kept so far.
    seen: Vec<u32>,
    /// The young neutrals whose steps were followed already.
    followed: Marks,
    /// The older ones.
    followed_older: Set<u32>,
    /// The neutrals on the way of the steps being followed.
    way: Vec<Neutral>,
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

impl Marker<'_> {
    /// The value a value stands for: what a forced suspension came to.
    fn forced(&self, mut value: Value) -> Value {
        while let ValueForm::Suspended(suspended) = value.as_it_stands()
            && let Some(forced) = self.nodes.suspensions[suspended.0].forced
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
            let start = self.nodes.frames[frame.0].start;
            for slot in start + seen..start + visible {
                self.slot(slot);
            }
        }
    }

    /// Follows the steps of a neutral: where they end at a value that
    /// is no neutral, each neutral on the way has that value for its
    /// cell. Each neutral is followed once in a collection.
    fn follow(&mut self, first: Neutral) {
        self.way.clear();
        let mut at = first;
        let weak = loop {
            let index = at.0.index();
            let again = if index >= self.followed.base() {
                !self.followed.mark(index)
            } else {
                !self.followed_older.insert(index as u32)
            };
            let node = self.nodes.neutrals[at.0];
            if node.compared || node.passed || self.nodes.rests(node.head) {
                break None;
            }
            let Some(cell) = node.unfolded else {
                break None;
            };
            let forced = self.forced(cell);
            match forced.as_it_stands() {
                ValueForm::Neutral(next) if !again => {
                    self.way.push(at);
                    at = next;
                }
                _ if crate::nodes::is_whole(forced) => break Some(forced),
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Local(_)
                | ValueForm::Unknown(_)
                | ValueForm::Neutral(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => break None,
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
            self.readings
                .give_weak_head(self.nodes, self.cells, self.collection, neutral, weak);
        }
        self.value(&mut weak);
    }

    /// Reads the fields of each kept node until none is left.
    // tidy(ends): each node kept once, when it is moved
    fn drain(&mut self) {
        while let Some(work) = self.work.pop() {
            match work {
                Work::Closure(closure) => {
                    let mut node = self.nodes.closures[closure.0];
                    node.each(self);
                    self.nodes.closures[closure.0] = node;
                }
                Work::Rigid(rigid) => {
                    let mut node = self.nodes.rigids[rigid.0];
                    node.each(self);
                    self.nodes.rigids[rigid.0] = node;
                }
                Work::Tuple(tuple) => {
                    let mut node = self.nodes.tuples[tuple.0];
                    node.each(self);
                    self.nodes.tuples[tuple.0] = node;
                }
                Work::Constructed(constructed) => {
                    let mut node = self.nodes.constructeds[constructed.0];
                    node.each(self);
                    self.nodes.constructeds[constructed.0] = node;
                }
                Work::Literal(literal) => {
                    let mut node = self.nodes.literals[literal.0];
                    node.each(self);
                    self.nodes.literals[literal.0] = node;
                }
                Work::Local(local) => {
                    let mut node = self.nodes.locals[local.0];
                    node.each(self);
                    self.nodes.locals[local.0] = node;
                }
                Work::Neutral(neutral) => self.read_neutral(neutral),
                Work::Suspended(suspended) => {
                    let mut node = self.nodes.suspensions[suspended.0];
                    node.each(self);
                    self.nodes.suspensions[suspended.0] = node;
                }
                Work::Flexible(flexible) => {
                    let mut node = self.nodes.flexibles[flexible.0];
                    node.each(self);
                    self.nodes.flexibles[flexible.0] = node;
                }
                Work::Cast(cast) => {
                    let mut node = self.nodes.casts[cast.0];
                    node.each(self);
                    self.nodes.casts[cast.0] = node;
                }
                Work::Ap(ap) => {
                    let mut node = self.nodes.aps[ap.0];
                    node.each(self);
                    self.nodes.aps[ap.0] = node;
                }
                Work::Frame(frame) => {
                    let mut parent = self.nodes.frames[frame.0].parent;
                    self.environment(&mut parent);
                }
                Work::Slot(slot) => {
                    let mut value = self.nodes.values[slot as usize];
                    optional(&mut value, self);
                    self.nodes.values[slot as usize] = value;
                }
            }
        }
    }

    /// The fields of a neutral, its cell first given the weak head its
    /// steps end at, and the answer kept through it.
    fn read_neutral(&mut self, neutral: Neutral) {
        self.follow(neutral);
        let mut node = self.nodes.neutrals[neutral.0];
        node.each(self);
        self.nodes.neutrals[neutral.0] = node;
        if self.through
            && let Some(mut answer) = self.answers.holds_through(neutral)
        {
            self.value(&mut answer);
        }
    }

    /// What a run wrote into an older value.
    fn written(&mut self, written: Written) {
        match written {
            Written::Cell(Cell::Unfolded(neutral)) => self.read_neutral(neutral),
            Written::Cell(Cell::Forced(suspended)) => {
                let mut forced = self.nodes.suspensions[suspended.0].forced;
                optional(&mut forced, self);
                self.nodes.suspensions[suspended.0].forced = forced;
            }
            Written::Cell(Cell::Solved(flexible)) => {
                let mut solved = self.nodes.flexibles[flexible.0].solved;
                optional(&mut solved, self);
                self.nodes.flexibles[flexible.0].solved = solved;
            }
            Written::Slot(slot) => {
                let mut value = self.nodes.values[slot as usize];
                optional(&mut value, self);
                self.nodes.values[slot as usize] = value;
            }
        }
    }
}

impl Visitor for Marker<'_> {
    fn value(&mut self, value: &mut Value) {
        *value = self.forced(*value);
        match value.as_it_stands() {
            ValueForm::FunctionType(closure)
            | ValueForm::Function(closure)
            | ValueForm::TupleType(closure) => {
                keep!(self, closures, Closure, closure);
            }
            ValueForm::Rigid(rigid) => keep!(self, rigids, Rigid, rigid),
            ValueForm::Tuple(tuple) => keep!(self, tuples, Tuple, tuple),
            ValueForm::Constructed(constructed) => {
                keep!(self, constructeds, Constructed, constructed)
            }
            ValueForm::Literal(literal) => keep!(self, literals, Literal, literal),
            ValueForm::Local(local) => keep!(self, locals, Local, local),
            ValueForm::Unknown(flexible) => keep!(self, flexibles, Flexible, flexible),
            ValueForm::Neutral(neutral) => keep!(self, neutrals, Neutral, neutral),
            ValueForm::Suspended(suspended) => keep!(self, suspensions, Suspended, suspended),
            ValueForm::Sort(..) | ValueForm::Over(_) => {}
        }
    }

    fn closure(&mut self, closure: &mut Closure) {
        keep!(self, closures, Closure, *closure);
    }

    fn rigid(&mut self, rigid: &mut Rigid) {
        keep!(self, rigids, Rigid, *rigid);
    }

    fn local(&mut self, local: &mut Local) {
        keep!(self, locals, Local, *local);
    }

    fn neutral(&mut self, neutral: &mut Neutral) {
        keep!(self, neutrals, Neutral, *neutral);
    }

    fn suspended(&mut self, suspended: &mut Suspended) {
        keep!(self, suspensions, Suspended, *suspended);
    }

    fn flexible(&mut self, flexible: &mut Flexible) {
        keep!(self, flexibles, Flexible, *flexible);
    }

    fn cast(&mut self, cast: &mut Cast) {
        keep!(self, casts, Cast, *cast);
    }

    fn ap(&mut self, ap: &mut Ap) {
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

impl Visitor for Kept<'_> {
    fn value(&mut self, value: &mut Value) {
        match value.as_it_stands_mut() {
            ValueForm::FunctionType(closure)
            | ValueForm::Function(closure)
            | ValueForm::TupleType(closure) => {
                Self::holds(&self.0.closures, closure.0);
            }
            ValueForm::Rigid(rigid) => Self::holds(&self.0.rigids, rigid.0),
            ValueForm::Tuple(tuple) => Self::holds(&self.0.tuples, tuple.0),
            ValueForm::Constructed(constructed) => Self::holds(&self.0.constructeds, constructed.0),
            ValueForm::Literal(literal) => Self::holds(&self.0.literals, literal.0),
            ValueForm::Local(local) => Self::holds(&self.0.locals, local.0),
            ValueForm::Unknown(flexible) => Self::holds(&self.0.flexibles, flexible.0),
            ValueForm::Neutral(neutral) => Self::holds(&self.0.neutrals, neutral.0),
            ValueForm::Suspended(suspended) => Self::holds(&self.0.suspensions, suspended.0),
            ValueForm::Sort(..) | ValueForm::Over(_) => {}
        }
    }

    fn closure(&mut self, closure: &mut Closure) {
        Self::holds(&self.0.closures, closure.0);
    }

    fn rigid(&mut self, rigid: &mut Rigid) {
        Self::holds(&self.0.rigids, rigid.0);
    }

    fn local(&mut self, local: &mut Local) {
        Self::holds(&self.0.locals, local.0);
    }

    fn neutral(&mut self, neutral: &mut Neutral) {
        Self::holds(&self.0.neutrals, neutral.0);
    }

    fn suspended(&mut self, suspended: &mut Suspended) {
        Self::holds(&self.0.suspensions, suspended.0);
    }

    fn flexible(&mut self, flexible: &mut Flexible) {
        Self::holds(&self.0.flexibles, flexible.0);
    }

    fn cast(&mut self, cast: &mut Cast) {
        Self::holds(&self.0.casts, cast.0);
    }

    fn ap(&mut self, ap: &mut Ap) {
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

impl Visitor for Mover<'_> {
    fn value(&mut self, value: &mut Value) {
        match value.as_it_stands_mut() {
            ValueForm::FunctionType(closure)
            | ValueForm::Function(closure)
            | ValueForm::TupleType(closure) => {
                moved(&self.0.closures, &mut closure.0);
            }
            ValueForm::Rigid(rigid) => moved(&self.0.rigids, &mut rigid.0),
            ValueForm::Tuple(tuple) => moved(&self.0.tuples, &mut tuple.0),
            ValueForm::Constructed(constructed) => moved(&self.0.constructeds, &mut constructed.0),
            ValueForm::Literal(literal) => moved(&self.0.literals, &mut literal.0),
            ValueForm::Local(local) => moved(&self.0.locals, &mut local.0),
            ValueForm::Unknown(flexible) => moved(&self.0.flexibles, &mut flexible.0),
            ValueForm::Neutral(neutral) => moved(&self.0.neutrals, &mut neutral.0),
            ValueForm::Suspended(suspended) => moved(&self.0.suspensions, &mut suspended.0),
            ValueForm::Sort(..) | ValueForm::Over(_) => {}
        }
    }

    fn closure(&mut self, closure: &mut Closure) {
        moved(&self.0.closures, &mut closure.0);
    }

    fn rigid(&mut self, rigid: &mut Rigid) {
        moved(&self.0.rigids, &mut rigid.0);
    }

    fn local(&mut self, local: &mut Local) {
        moved(&self.0.locals, &mut local.0);
    }

    fn neutral(&mut self, neutral: &mut Neutral) {
        moved(&self.0.neutrals, &mut neutral.0);
    }

    fn suspended(&mut self, suspended: &mut Suspended) {
        moved(&self.0.suspensions, &mut suspended.0);
    }

    fn flexible(&mut self, flexible: &mut Flexible) {
        moved(&self.0.flexibles, &mut flexible.0);
    }

    fn cast(&mut self, cast: &mut Cast) {
        moved(&self.0.casts, &mut cast.0);
    }

    fn ap(&mut self, ap: &mut Ap) {
        moved(&self.0.aps, &mut ap.0);
    }

    fn arguments(&mut self, arguments: &mut Arguments) {
        // A value kept slides down, so its index fits where it did.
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

impl Collection {
    /// Says that the outermost run of the machine begins: what is made
    /// from here on is young, of the nodes, the answers kept of them, the
    /// trail and the cells that went past a variable.
    pub(crate) fn run_begins(
        &mut self,
        nodes: &Nodes,
        answers: &KeptAnswers,
        cells: &Cells,
        readings: &Readings,
    ) {
        self.written.clear();
        self.young = Some(Young {
            closures: nodes.closures.len(),
            rigids: nodes.rigids.len(),
            tuples: nodes.tuples.len(),
            constructeds: nodes.constructeds.len(),
            literals: nodes.literals.len(),
            words: nodes.words.len(),
            locals: nodes.locals.len(),
            neutrals: nodes.neutrals.len(),
            suspensions: nodes.suspensions.len(),
            flexibles: nodes.flexibles.len(),
            casts: nodes.casts.len(),
            aps: nodes.aps.len(),
            frames: nodes.frames.len(),
            values: nodes.values.len(),
            rows: nodes.rows.len(),
            answers: answers.young(),
            mentions: nodes.mentions.len(),
            suspended: nodes.suspended.len(),
            trail: cells.position(),
            passed_cells: readings.passed_cells(),
        });
    }

    /// Says that the run ended: what it left is as old as the rest.
    #[inline]
    pub(crate) fn run_ends(&mut self) {
        self.clear();
    }

    /// How many nodes and slots the run in work made and still holds.
    pub(crate) fn young_nodes(&self, nodes: &Nodes) -> usize {
        let Some(young) = &self.young else {
            return 0;
        };
        (nodes.closures.len() - young.closures)
            + (nodes.rigids.len() - young.rigids)
            + (nodes.tuples.len() - young.tuples)
            + (nodes.constructeds.len() - young.constructeds)
            + (nodes.literals.len() - young.literals)
            + (nodes.locals.len() - young.locals)
            + (nodes.neutrals.len() - young.neutrals)
            + (nodes.suspensions.len() - young.suspensions)
            + (nodes.flexibles.len() - young.flexibles)
            + (nodes.casts.len() - young.casts)
            + (nodes.aps.len() - young.aps)
            + (nodes.frames.len() - young.frames)
            + (nodes.values.len() - young.values)
    }

    /// Asserts what marking leaves: every root, every cell a run wrote
    /// and every kept young node names only values that are kept.
    fn check_kept(
        &self,
        nodes: &mut Nodes,
        marked: &Marked,
        roots: &mut dyn FnMut(&mut dyn Visitor),
    ) {
        let kept = &mut Kept(marked);
        roots(kept);
        for &written in &self.written {
            match written {
                Written::Cell(Cell::Unfolded(neutral)) => {
                    optional(&mut nodes.neutrals[neutral.0].unfolded, kept);
                }
                Written::Cell(Cell::Forced(suspended)) => {
                    optional(&mut nodes.suspensions[suspended.0].forced, kept);
                }
                Written::Cell(Cell::Solved(flexible)) => {
                    optional(&mut nodes.flexibles[flexible.0].solved, kept);
                }
                Written::Slot(slot) => optional(&mut nodes.values[slot as usize], kept),
            }
        }
        macro_rules! table {
            ($table:ident) => {
                for index in marked.$table.base()..nodes.$table.len() {
                    if marked.$table.is_marked(index) {
                        let mut node = nodes.$table[Id::from_index(index)];
                        node.each(kept);
                    }
                }
            };
        }
        table!(closures);
        table!(rigids);
        table!(tuples);
        table!(constructeds);
        macro_rules! of_unknowns {
            ($table:ident) => {
                for index in marked.$table.base()..nodes.$table.len() {
                    if marked.$table.is_marked(index) {
                        let mut node = nodes.$table[Id::from_index(index)];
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
        for index in marked.frames.base()..nodes.frames.len() {
            if marked.frames.is_marked(index) {
                let mut parent = nodes.frames[Id::from_index(index)].parent;
                Visitor::environment(kept, &mut parent);
            }
        }
        for (slot, &value) in nodes.values.iter().enumerate().skip(marked.values.base()) {
            if marked.values.is_marked(slot) {
                let mut value = value;
                optional(&mut value, kept);
            }
        }
    }

    /// Drops what the run in work made that nothing reaches, and slides
    /// the rest down. `roots` shows a visitor each value the machine
    /// holds, and is asked twice: to keep, then to rename.
    pub(crate) fn collect(
        &mut self,
        nodes: &mut Nodes,
        answers: &mut KeptAnswers,
        cells: &mut Cells,
        readings: &mut Readings,
        roots: &mut dyn FnMut(&mut dyn Visitor),
    ) {
        let Some(young) = self.young else {
            return;
        };
        // No run makes a row of an `Equal`: were one made, it would hold
        // young values this walk does not read.
        if nodes.rows.len() != young.rows {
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
        marked.closures.reset(young.closures, nodes.closures.len());
        marked.rigids.reset(young.rigids, nodes.rigids.len());
        marked.tuples.reset(young.tuples, nodes.tuples.len());
        marked
            .constructeds
            .reset(young.constructeds, nodes.constructeds.len());
        marked.literals.reset(young.literals, nodes.literals.len());
        marked.locals.reset(young.locals, nodes.locals.len());
        marked.neutrals.reset(young.neutrals, nodes.neutrals.len());
        marked
            .suspensions
            .reset(young.suspensions, nodes.suspensions.len());
        marked
            .flexibles
            .reset(young.flexibles, nodes.flexibles.len());
        marked.casts.reset(young.casts, nodes.casts.len());
        marked.aps.reset(young.aps, nodes.aps.len());
        marked.frames.reset(young.frames, nodes.frames.len());
        marked.values.reset(young.values, nodes.values.len());
        seen.clear();
        seen.resize(nodes.frames.len() - young.frames, 0);
        followed.reset(young.neutrals, nodes.neutrals.len());
        followed_older.clear();
        let mut marker = Marker {
            seen,
            followed,
            followed_older,
            way,
            through: answers.kept_through_since(young.answers),
            nodes: &mut *nodes,
            answers: &*answers,
            cells: &mut *cells,
            readings: &*readings,
            collection: &mut *self,
            marked,
            work,
        };
        roots(&mut marker);
        // A member mentioned in the run is one value from then on.
        mentioned.clear();
        mentioned.extend(
            marker
                .nodes
                .mentions
                .since(young.mentions)
                .map(|(_, value)| value),
        );
        for value in &mut mentioned {
            marker.value(value);
        }
        // An answer kept through an older neutral.
        older.clear();
        older.extend(
            marker
                .answers
                .through_since(young.answers)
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
        while at < marker.collection.written.len() {
            let written = marker.collection.written[at];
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
        self.written.sort_unstable();
        self.written.dedup();
        if cfg!(debug_assertions) {
            self.check_kept(nodes, &marked, roots);
        }
        marked.count();
        let mover = &mut Mover(&marked);

        // The answers and the trail name a neutral only while it is
        // kept.
        let suspensions = &nodes.suspensions;
        answers.keep_young(
            young.answers,
            |mut neutral, mut answer| {
                if !marked.neutrals.is_marked(neutral.0.index()) {
                    return None;
                }
                while let ValueForm::Suspended(suspended) = answer.as_it_stands()
                    && let Some(forced) = suspensions[suspended.0].forced
                {
                    answer = forced;
                }
                Visitor::neutral(mover, &mut neutral);
                mover.value(&mut answer);
                Some((neutral, answer))
            },
            |mut neutral| {
                if !marked.neutrals.is_marked(neutral.0.index()) {
                    return None;
                }
                Visitor::neutral(&mut Mover(&marked), &mut neutral);
                Some(neutral)
            },
        );
        // A suspension the run made moves or goes: it is made again where
        // its term is read again.
        nodes.suspended.truncate(young.suspended);
        nodes.mentions.keep_since(young.mentions, |key, mut value| {
            mover.value(&mut value);
            Some((key, value))
        });
        cells.keep_since(young.trail, |cell| match cell {
            Cell::Unfolded(mut neutral) if marked.neutrals.is_marked(neutral.0.index()) => {
                Visitor::neutral(&mut Mover(&marked), &mut neutral);
                Some(Cell::Unfolded(neutral))
            }
            Cell::Forced(mut suspended) if marked.suspensions.is_marked(suspended.0.index()) => {
                Visitor::suspended(&mut Mover(&marked), &mut suspended);
                Some(Cell::Forced(suspended))
            }
            Cell::Solved(mut flexible) if marked.flexibles.is_marked(flexible.0.index()) => {
                Visitor::flexible(&mut Mover(&marked), &mut flexible);
                Some(Cell::Solved(flexible))
            }
            Cell::Unfolded(_) | Cell::Forced(_) | Cell::Solved(_) => None,
        });
        readings.keep_passed_since(young.passed_cells, |mut neutral| {
            marked.neutrals.is_marked(neutral.0.index()).then(|| {
                Visitor::neutral(&mut Mover(&marked), &mut neutral);
                neutral
            })
        });

        // The cells of older values, which stay where they are.
        for &written in &self.written {
            match written {
                Written::Cell(Cell::Unfolded(neutral)) => {
                    optional(&mut nodes.neutrals[neutral.0].unfolded, mover);
                }
                Written::Cell(Cell::Forced(suspended)) => {
                    optional(&mut nodes.suspensions[suspended.0].forced, mover);
                }
                Written::Cell(Cell::Solved(flexible)) => {
                    optional(&mut nodes.flexibles[flexible.0].solved, mover);
                }
                Written::Slot(slot) => optional(&mut nodes.values[slot as usize], mover),
            }
        }
        roots(mover);

        nodes
            .closures
            .keep(&marked.closures, |node| node.each(mover));
        nodes.rigids.keep(&marked.rigids, |node| node.each(mover));
        nodes.tuples.keep(&marked.tuples, |node| node.each(mover));
        nodes
            .constructeds
            .keep(&marked.constructeds, |node| node.each(mover));
        // The words of a young number follow its node: no two nodes
        // share words and each wrote its own after those before it, so
        // the kept ones slide down in the order of their nodes.
        let (words, mut to) = (&mut nodes.words, young.words);
        nodes.literals.keep(&marked.literals, |node| {
            node.each(mover);
            if let Some(Magnitude::Large { start, length }) = node.magnitude() {
                let from = *start as usize;
                if from >= young.words {
                    words.copy_within(from..from + *length as usize, to);
                    // `to` is at most `from`: the words slide down.
                    *start = to as u32;
                    to += *length as usize;
                }
            }
        });
        words.truncate(to);
        nodes.locals.keep(&marked.locals, |node| node.each(mover));
        nodes
            .neutrals
            .keep(&marked.neutrals, |node| node.each(mover));
        nodes
            .suspensions
            .keep(&marked.suspensions, |node| node.each(mover));
        nodes
            .flexibles
            .keep(&marked.flexibles, |node| node.each(mover));
        nodes.casts.keep(&marked.casts, |node| node.each(mover));
        nodes.aps.keep(&marked.aps, |node| node.each(mover));
        nodes.frames.keep(&marked.frames, |node| {
            Visitor::environment(mover, &mut node.parent);
            // A value kept slides down, so its index fits where it did.
            node.start = marked.values.moved(node.start as usize) as u32;
        });
        let mut to = young.values;
        for from in young.values..nodes.values.len() {
            if marked.values.is_marked(from) {
                let mut value = nodes.values[from];
                optional(&mut value, mover);
                nodes.values[to] = value;
                to += 1;
            }
        }
        nodes.values.truncate(to);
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
