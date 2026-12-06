//! Evaluation: from a term and an environment to a value.
//!
//! Normalization by evaluation with no substitution, glued (Kovács,
//! smalltt, `README.md` and `src/Evaluation.hs`): a mention of a definition
//! is not opened. It is a neutral value whose head is the definition, small
//! and the same wherever it is mentioned, and the value with the head
//! opened is computed when first asked and kept in the neutral's cell. An
//! elimination of such a neutral is a neutral again, so a comparison can
//! try the two as written before it opens either.
//!
//! An argument that is a call or a `match` is suspended and computed at
//! most once; a proof handed to a function that never looks at it is never
//! run. Any other argument is cheap and evaluated at once.
//!
//! **One value of a term.** A term in an environment has one value in a
//! check: its suspension (`Region::suspended`), made once for the
//! instance, the term and the environment, and forced once. An argument
//! is that suspension. A term a rule asks outside a run of the machine is
//! forced through it (`evaluate`), so the declared type of a mention, the
//! type of a binder that each rule reading it asks, and a body asked twice
//! are evaluated once and are one value, which every answer kept by value
//! serves. Inside a run the machine reads it where a part or a rule made
//! it, at a term whose value it reads at once, the subject of a
//! projection, the function of a call, the scrutinee of a `match`, and
//! makes none there (`held_or_entered`): a chain `s.f(1).f(1)...f(1)`
//! whose every level a rule typed is evaluated once, and not once a
//! level. A variable, a sort and a mention are their value wherever they
//! are read and are suspended nowhere; a member is one value under its
//! mention (`member`). A frame is given each value once (`Telescope`), so
//! an environment fixes its values. Lean's kernel keys what it found by
//! the expression, whose free variables are unique
//! (`src/kernel/type_checker.cpp`, `m_whnf_core`, `m_whnf`,
//! `m_infer_type`); Rocq types through a table of terms hash-consed in
//! their context (`kernel/hConstr.mli`, `typeops.ml`, `execute`) and
//! updates a cell once (`kernel/cClosure.ml`, `Zupdate`). Rocq keeps a
//! type only for a subterm that occurs twice, which a pass over the whole
//! term tells it; a rule here asks one term at a time, so each term asked
//! costs a suspension and an entry. Values are not hash-consed by their
//! shape: beta makes new values no table shares (smalltt, `README.md`,
//! On hash consing). A forced value is kept only where its forcing read
//! no refinement and not the position (`Region::keep_forced`); a step of
//! a neutral that read a refinement is kept in its cell until the
//! refinement ends (`Region::keep_step`). One whose head is an unknown is
//! that unknown, read through its solution as any value given before it
//! was solved. O(1) expected for each term asked,
//! and a suspension and an entry for each term a rule asks in an
//! environment, which go with the check, with a rollback, or, for what a
//! run made, at a collection.
//!
//! One evaluator reads the terms of the block in work, a builder, and
//! those of every frozen block it reaches: a closure names its instance,
//! and the instance its block.
//!
//! A sequence is evaluated in a loop: one frame holds the names of all its
//! statements, each statement is evaluated in order into its slots, with
//! the names before it visible, and the result goes on in the same loop.
//! The environment of the statement after `i` names is that frame with `i`
//! of its values visible, so no environment is copied and a name of the
//! sequence is found in one step. O(the statements) in time and in space,
//! and no nesting for their number. The value of a statement is computed
//! when the statement is reached, with no definition opened, so reading a
//! name later never computes through the names before it. The same layout
//! serves the rule of a sequence (`forms.rs`), which gives each slot a
//! binding: a local that has the value.
//!
//! **The machine.** Evaluation is one loop over a stack of its own, in
//! the heap (`Pending`): what waits for a value is pushed, the term that
//! gives the value is entered, and the value is given to what waited.
//! The function of a call, the scrutinee of a `match`, the value of a
//! statement, a suspension that is forced, the solution of an unknown,
//! a definition or a binding that is opened and the neutral it is
//! opened under each wait there, so nothing of evaluation nests on the
//! stack of the thread: a chain of a million definitions, each waiting
//! on the one before, and a function that calls itself a million times
//! are a million entries of at most 40 bytes. Rocq's lazy machine has
//! the same shape (`kernel/cClosure.ml`: `knh` and `knr` loop over a
//! list of `Zapp`, `ZcaseT`, `Zproj` and `Zupdate`), and the update
//! frames are those of the STG machine (Peyton Jones, "Implementing
//! lazy functional languages on stock hardware", 1992).
//!
//! A level that waits for a value which itself waits becomes the
//! elimination of a neutral, and opening the neutral pushes it back. So
//! an evaluation that stops is kept as the spine of a neutral, each link
//! with the cell that holds it opened, and is taken up from there and
//! never run again. Evaluation calls no comparison and is never rolled
//! back inside, so the stack is empty between two runs of the machine;
//! a refusal leaves it as it was.
//!
//! **What a cell keeps.** The cell of a neutral holds the neutral with
//! its head opened one step, which is what lets a comparison try two
//! calls as written. Once an opening ends at a value that is no neutral,
//! with nothing read that a refinement gave, the cell of the neutral it
//! began at holds that value (`Pending::Opening`), and the steps
//! between are held by nothing: a collection drops them (`collect.rs`).
//! A comparison that wants the step makes it again (`stepped`). A
//! member mentioned under one reading is one value, wherever it is
//! mentioned: a definition one neutral, so its body is opened once and
//! its value held once (Rocq keeps one value for each constant of a
//! conversion, `kernel/cClosure.ml`, `Table`), and a member that never
//! unfolds one rigid, so an answer kept of it serves every mention
//! (`member`).
//!
//! Time: O(1) for each step, and for a variable one step for each frame
//! between it and its binder; a collection costs what it keeps, and
//! runs once the run made four times what the last one kept. Space:
//! what is reachable from the stack of the machine and from the values
//! older than the run, and one entry of the stack for each value that
//! is waited for at one time. The bounds are the steps of the check
//! (`Limits::steps`) and its bytes (`Limits::space`), and no depth. A tuple written inside a tuple is the one thing evaluated by a
//! nested run of the machine, one level of the growing stack for each
//! level of the term (`argument`).
//!
//! tidy(tests_variant Value): the crate of values, whose machine reads each kind of value it
//! computes

use luminus_terms::Unknown;
use std::fmt::Debug;

use luminus_terms::{
    Among, Binder, Block, BranchForm, Case, CaseAt, ConstructorNumber, Declaration, Depth, Ends,
    Form, Index, Kind, Kinded, Known, Primitive, Read, SequenceStatement, Site, Statements, Taker,
    Target, Term,
};

use std::sync::Arc;

use luminus_structures::{GrowingStack, deeper};

use crate::collect::Visitor;
use crate::limits::{Bounds, Shortcut, Wrong};
use crate::value::{
    Arguments, ClosureNode, Elimination, Environment, Flexible, FlexibleNode, Frame, Global, Head,
    Instance, InstanceNode, ListItems, LiteralNode, Mention, Neutral, ReadingStart, Region, Rigid,
    RigidNode, Since, Source, Suspended, SuspensionNode, Value,
};
use luminus_structures::Set;
use luminus_terms::Member;
use luminus_terms::TermBuilder;

struct SourceNode<'s> {
    /// None for the block in work.
    block: Option<&'s Arc<Block>>,
    /// For each slot of the block's imports read so far, what it names.
    resolved: Vec<Option<Global>>,
}

/// What `State::mark` keeps, to come back to.
pub struct StateMark<'s> {
    bounds: Bounds,
    pending: usize,
    computing: bool,
    alive: usize,
    dropped: usize,
    running: bool,
    _sources: std::marker::PhantomData<&'s ()>,
}

/// The state of one check, apart from who runs it.
pub struct State<'s> {
    pub(crate) region: Region,
    sources: Vec<SourceNode<'s>>,
    /// The reading of the block in work.
    pub(crate) root: Instance,
    /// What the definition in work spends (`within`): its budgets, which
    /// only refuse, and the tuning.
    pub(crate) bounds: Bounds,
    /// The steps left of the budget.
    pub(crate) steps: u64,
    /// The stack the walks of the check nest on (`nested`).
    pub(crate) stack: GrowingStack,
    /// The stack of the machine of evaluation: empty between two runs
    /// of it.
    pending: Vec<Pending>,
    /// Whether a function the rules compute is read as one: computed in
    /// binary, and a head of the arithmetic of conversion. The check of
    /// the equations that define such a function turns it off, so that
    /// the definition alone answers (`known.rs`, `stated_computed`).
    pub(crate) computing: bool,
    /// How many young nodes the last collection of the run in work
    /// left.
    alive: usize,
    /// How many nodes the collections of the run in work dropped: with
    /// those it still holds, what the run made.
    dropped: usize,
    /// Whether a run of the machine is in work: a run that begins then
    /// is inside a turn of it, whatever its stack holds.
    running: bool,
    /// The source of each block of types the rules write themselves, once
    /// it is read, by the address of the block.
    own_blocks: Vec<(*const Block, Source)>,
    /// Where the rules stand on the clock of the block in work.
    pub(crate) standing: Standing,
}

/// Where the rules stand in the block in work: after all it wrote, with
/// the `type` whose constructors are being written, which whoever drives
/// the rules says (`luminus_rules`, `Check::declare_former`).
#[derive(Clone, Copy, Debug)]
pub struct Standing {
    /// The `type` whose constructors are being written, which lacks some
    /// of them: its class is not final.
    forming: Option<luminus_terms::Member>,
}

impl Standing {
    const AFTER_ALL: Self = Self { forming: None };
}

/// What is known of the kind of a function type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kinding {
    Is(Kind),
    /// The least kind so far, of a function type that reads a `type` of
    /// the block that lacks constructors, and the unknown that stands
    /// for the kind.
    Least(Kind, Unknown),
    /// The unknown the kind waits on.
    Waits(Unknown),
}

pub use luminus_terms::Arm;

pub use crate::nodes::ConstructorShape;

/// What the machine does next.
#[derive(Clone, Copy)]
enum Control {
    /// Evaluates a term in an environment.
    Enter(ClosureNode),
    /// Gives a value to what waits for it, which may need it forced.
    Return(Value),
    /// Gives a value that is forced already to what waits for it.
    Deliver(Value),
    /// Opens the head of a neutral one step.
    Unfold(Neutral),
    /// The answer of `Unfold` for a neutral whose head does not open.
    Kept(Neutral),
}

/// What waits for a value: one level of the machine's stack. A level
/// that waits for a value which then waits itself becomes the
/// elimination of a neutral, and `Unfold` puts it back: the stack of an
/// evaluation that stopped is the spine of a neutral.
#[derive(Clone, Copy)]
enum Pending {
    /// Eliminates the value: a call, a field, or a case of a sequence
    /// that stopped.
    Eliminate(Elimination),
    /// A sequence, `given` of whose names have their values, at the
    /// statement of a cursor, whose value this is, or a `match`, whose
    /// value takes it up. `reads` says the statement takes the value
    /// apart. Apart from `Eliminate` so that a case that reduces makes no
    /// closure in the region. A sequence with no names, and a `match`,
    /// have no frame.
    Statement {
        closure: ClosureNode,
        names: Option<Frame>,
        given: u32,
        cursor: u32,
        /// How many names the sequence has: its frame holds as many
        /// slots, which a collection keeps while they are filled.
        slots: u32,
        reads: bool,
    },
    /// Keeps the value in the cell of a suspension, where nothing read
    /// since `since` rests on a refinement or the position.
    Forced { suspended: Suspended, since: Since },
    /// Keeps the value in the cell of an unknown, as its solution there.
    Solved(Flexible),
    /// The value is what the neutral eliminates, with its head opened:
    /// the neutral's own elimination is run on it. It is kept in the
    /// neutral's cell where nothing read since `since` rests on a
    /// refinement.
    Opened { neutral: Neutral, since: Since },
    /// The value is the weak head of what the neutral eliminates: the
    /// neutral's own elimination is run on it, unless nothing opened.
    /// `start` is where the reading of the opening began.
    Weak {
        neutral: Neutral,
        start: ReadingStart,
    },
    /// Keeps the value as the answer of `Weak` for the neutral: in its
    /// cell where it is a value that is no neutral and nothing read
    /// since `start` rests on a refinement, and as an answer otherwise.
    Through {
        neutral: Neutral,
        start: ReadingStart,
    },
    /// Keeps the value in the cell of a neutral, as the neutral opened,
    /// where nothing read since `since` rests on a refinement.
    Unfolded { neutral: Neutral, since: Since },
    /// Opens the value until its head is none. `first` is the first
    /// neutral opened, and `since` is where the opening began: where it ends at a value that is no neutral, with
    /// nothing read that rests on a refinement, that value is the cell
    /// of the first neutral, and the steps between are kept nowhere.
    Opening {
        first: Option<Neutral>,
        since: Since,
    },
    /// The value is an argument of the call a neutral is, at a parameter
    /// its list names, opened: the call does not unfold where it is a
    /// piece that waits, and the measures from `measure` on are asked
    /// otherwise.
    Piece { neutral: Neutral, measure: u32 },
    /// The value is an operand of the call a neutral is, of a function
    /// the rules compute on closed numbers (`numbers.rs`), opened: it
    /// is kept in its slot of `opened`, and once the operands the
    /// function reads are there the call is computed, or opened by its
    /// definition where its equations say nothing of them. `position`
    /// is its place in the order the operands open in (`opened_at`),
    /// and where the first, the one the equations take apart, waits,
    /// the call is opened by its definition at once. `since` is where
    /// the first operand began to open.
    Operand {
        neutral: Neutral,
        opened: Arguments,
        position: OperandPlace,
        since: Since,
    },
    /// Gives the value forced.
    Forcing,
}

const _: () = assert!(size_of::<Pending>() <= 40);

/// The place of an operand in the order the operands of a computed call
/// open in (`Pending::Operand`): a call computes on a few, so two bytes
/// hold it and the entry stays within its bytes.
#[derive(Clone, Copy)]
struct OperandPlace(u16);

impl OperandPlace {
    const FIRST: Self = Self(0);

    fn get(self) -> u32 {
        u32::from(self.0)
    }

    /// The next place, none past the last a call may have.
    fn next(self) -> Result<Self, Wrong> {
        self.0.checked_add(1).map(Self).ok_or(Wrong::malformed())
    }
}

/// How many copies of its item an array that repeats one holds, as
/// whoever asks for its value knows it (`State::array_at`).
pub enum Copies {
    /// The count as it stands, which the machine does not force.
    AsItStands,
    /// A closed number a rule that compares computed.
    Closed(Vec<u32>),
    /// A count that stays open, with the `replicate` the block states
    /// it read.
    Open { count: Value, replicate: Value },
}

/// The arms of a case (`State::case_arms`): each constructor it names,
/// its rest's among them, in order, with how many fields its arm binds,
/// its hypotheses aside; its motive; and its default branch.
#[derive(Clone, Debug)]
pub struct CaseArms {
    pub named: Vec<(ConstructorNumber, usize)>,
    pub motive: luminus_terms::Branch,
    pub default: Option<luminus_terms::Branch>,
}

/// How many times an array takes the one item it repeats: a closed
/// number of times, or a count that stays open.
enum Repeated {
    Closed(Vec<u32>),
    Open { count: Value, replicate: Value },
}

/// Whether evaluating a term makes a node: anything but a variable, a
/// mention and a sort, whose value is one wherever it is read.
fn makes_a_node(form: Form<'_, Unknown>) -> bool {
    !match form {
        Form::Variable(..) | Form::Mention(..) | Form::Sort(..) => true,
        Form::FunctionType { .. }
        | Form::Function { .. }
        | Form::Application { .. }
        | Form::Sequence { .. }
        | Form::Match(..)
        | Form::TupleType { .. }
        | Form::Tuple { .. }
        | Form::Projection { .. }
        | Form::Primitive { .. }
        | Form::Cast { .. }
        | Form::Decided { .. }
        | Form::Ap { .. }
        | Form::Number { .. }
        | Form::Offset { .. }
        | Form::List { .. }
        | Form::Unknown { .. } => false,
    }
}

impl Control {
    /// Shows each value the control holds.
    fn each(&mut self, visitor: &mut dyn Visitor) {
        match self {
            Self::Enter(closure) => closure.each(visitor),
            Self::Return(value) | Self::Deliver(value) => visitor.value(value),
            Self::Unfold(neutral) | Self::Kept(neutral) => visitor.neutral(neutral),
        }
    }
}

impl Pending {
    /// Shows each value the level holds.
    fn each(&mut self, visitor: &mut dyn Visitor) {
        match self {
            Self::Eliminate(elimination) => elimination.each(visitor),
            Self::Statement {
                closure,
                names,
                slots,
                ..
            } => {
                closure.each(visitor);
                if let Some(names) = names {
                    visitor.names(names, *slots);
                }
            }
            Self::Forced { suspended, .. } => visitor.suspended(suspended),
            Self::Solved(flexible) => visitor.flexible(flexible),
            Self::Opened { neutral, .. }
            | Self::Unfolded { neutral, .. }
            | Self::Weak { neutral, .. }
            | Self::Through { neutral, .. }
            | Self::Piece { neutral, .. } => visitor.neutral(neutral),
            Self::Opening { first, .. } => {
                if let Some(first) = first {
                    visitor.neutral(first);
                }
            }
            Self::Operand {
                neutral, opened, ..
            } => {
                visitor.neutral(neutral);
                visitor.arguments(opened);
            }
            Self::Forcing => {}
        }
    }

    /// Whether it reads the value it waits for, which is then forced.
    fn reads(&self) -> bool {
        match self {
            Self::Eliminate(_) | Self::Opening { .. } | Self::Forcing => true,
            Self::Statement { reads, .. } => *reads,
            Self::Forced { .. }
            | Self::Solved(_)
            | Self::Opened { .. }
            | Self::Weak { .. }
            | Self::Through { .. }
            | Self::Unfolded { .. }
            | Self::Piece { .. }
            | Self::Operand { .. } => false,
        }
    }
}

impl<'s> State<'s> {
    pub fn new(mut region: Region, bounds: Bounds) -> Self {
        region.clear();
        let root = Instance(region.instances.push(InstanceNode {
            source: Source(0),
            under: None,
        }));
        Self {
            region,
            sources: vec![SourceNode {
                block: None,
                resolved: Vec::new(),
            }],
            root,
            bounds,
            steps: bounds.steps(),
            stack: GrowingStack::new(bounds.stack, bounds.stacks),
            pending: Vec::new(),
            computing: true,
            alive: 0,
            dropped: 0,
            running: false,
            own_blocks: Vec::new(),
            standing: Standing::AFTER_ALL,
        }
    }

    /// Says which `type` of the block in work has its constructors being
    /// written, if one has.
    #[inline]
    pub fn forming(
        &mut self,
        former: Option<luminus_terms::Member>,
    ) -> Option<luminus_terms::Member> {
        std::mem::replace(&mut self.standing.forming, former)
    }

    /// Whether the cycle of calls of a definition of the block in work
    /// is whole: the block states how it ends (`termination.rs`). The
    /// rules stand after all the block wrote. Only then does it unfold
    /// inside its block. O(1).
    #[inline]
    pub fn whole(&self, root: &impl Read, member: luminus_terms::Member) -> bool {
        root.termination(member).is_some()
    }

    /// Whether every `type` of the block in work has every constructor
    /// it will have where the rules stand. O(1).
    #[inline]
    #[must_use]
    pub fn former_whole_all(&self) -> bool {
        self.standing.forming.is_none()
    }

    /// Whether a `type` of the block in work has every constructor it
    /// will have where the rules stand. O(1).
    #[inline]
    pub fn former_whole(&self, member: luminus_terms::Member) -> bool {
        self.standing.forming != Some(member)
    }

    /// What a member of the block in work is where the rules stand,
    /// after all the block wrote: none before it is written. A
    /// definition declared ahead is told apart by whether its cycle is
    /// whole (`whole`). O(1).
    fn declared_here(
        &self,
        root: &impl Read,
        member: luminus_terms::Member,
    ) -> Option<Declaration> {
        root.written(member)?;
        root.declaration(member)
    }

    /// The state to come back to (`Check::checkpoint`), apart from the
    /// region: what nests, by a copy. The steps spent since stay spent:
    /// an attempt given up was work done. The blocks read stay read: each
    /// is a source the answers kept by block are keyed by, which outlive
    /// a rollback, so a source is never numbered again for another. The stack the walks nest on is as deep again once the walk
    /// that took the mark returns to it, whatever ended what it called.
    pub fn mark(&self) -> StateMark<'s> {
        let Self {
            region: _,
            sources: _,
            root: _,
            bounds,
            steps: _,
            stack: _,
            pending,
            computing,
            alive,
            dropped,
            running,
            own_blocks: _,
            // The driver says where it stands, between its attempts.
            standing: _,
            // What was read stays read.
        } = self;
        StateMark {
            bounds: *bounds,
            pending: pending.len(),
            computing: *computing,
            alive: *alive,
            dropped: *dropped,
            running: *running,
            _sources: std::marker::PhantomData,
        }
    }

    pub fn back(&mut self, mark: StateMark<'s>) {
        let StateMark {
            bounds,
            pending,
            computing,
            alive,
            dropped,
            running,
            _sources: _,
        } = mark;
        self.bounds = bounds;
        self.pending.truncate(pending);
        self.computing = computing;
        self.alive = alive;
        self.dropped = dropped;
        self.running = running;
    }

    /// From here on, the check spends within `limits`: each budget
    /// whole again, as a definition begins (`language/errors.md`,
    /// Limits). The tuning stays that of the check.
    #[inline]
    pub fn within(&mut self, bounds: Bounds) {
        self.bounds = Bounds {
            steps: bounds.steps,
            stack: bounds.stack,
            space: bounds.space,
            ..self.bounds
        };
        self.steps = bounds.steps;
        self.stack.limit(bounds.stack);
    }

    /// The region of values the check held, for the next check.
    #[must_use]
    #[inline]
    pub fn into_region(self) -> Region {
        self.region
    }

    /// The region of values the check holds. O(1).
    #[inline]
    pub fn region(&self) -> &Region {
        &self.region
    }

    /// What the rules may change of the region (`Values`). O(1).
    #[inline]
    pub fn values(&mut self) -> crate::value::Values<'_> {
        crate::value::Values(&mut self.region)
    }

    /// The reading of the block in work. O(1).
    #[inline]
    pub fn root(&self) -> Instance {
        self.root
    }

    /// The steps left of the budget of the definition in work. O(1).
    #[inline]
    pub fn steps_left(&self) -> u64 {
        self.steps
    }

    /// Makes the budget of steps whole again, and gives the steps that
    /// were left, which `steps_back` gives back: what is spent between
    /// the two is spent by no answer (`Check::steps_aside`). O(1).
    #[inline]
    pub fn steps_whole(&mut self) -> u64 {
        std::mem::replace(&mut self.steps, self.bounds.steps)
    }

    /// Gives back the steps `steps_whole` gave. O(1).
    #[inline]
    pub fn steps_back(&mut self, left: u64) {
        self.steps = left;
    }

    /// The stack the walks of the check grow: the rules and whoever
    /// drives them run a level of their own walks on it
    /// (`luminus_structures::deeper`), so one bound holds over all. O(1).
    #[inline]
    pub fn stack(&mut self) -> &mut GrowingStack {
        &mut self.stack
    }

    /// Whether evaluation takes a shortcut. O(1).
    #[inline]
    pub(crate) fn takes(&self, shortcut: Shortcut) -> bool {
        self.bounds.takes(shortcut)
    }

    /// Takes a shortcut or not from here on, and gives whether it was
    /// taken. O(1).
    #[inline]
    pub fn take(&mut self, shortcut: Shortcut, on: bool) -> bool {
        let was = self.takes(shortcut);
        self.bounds = self.bounds.with(shortcut, on);
        was
    }

    /// Reads a function the rules compute as one, or not, from here on,
    /// and gives whether it was read so (`computing`). O(1).
    #[inline]
    pub fn compute(&mut self, computing: bool) -> bool {
        std::mem::replace(&mut self.computing, computing)
    }

    #[inline]
    pub fn step(&mut self) -> Result<(), Wrong> {
        self.steps = self
            .steps
            .checked_sub(1)
            .ok_or(Wrong::Bound(crate::limits::Budget::Steps))?;
        Ok(())
    }

    /// One level of a walk that nests, on a stack that grows: refused
    /// where the stack may grow no more.
    #[inline]
    pub(crate) fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        deeper(self, |state| &mut state.stack, inside)
            .unwrap_or_else(|| Err(Wrong::Bound(crate::limits::Budget::Stack).into()))
    }

    #[inline]
    pub(crate) fn block(&self, instance: Instance) -> Option<&'s Block> {
        self.sources[self.region.instances[instance.0].source.0 as usize]
            .block
            .map(|block| &**block)
    }

    /// The value of a binding, for a rule that reads it. None for a
    /// variable.
    #[inline]
    pub fn opened_local(&mut self, local: crate::value::Local) -> Option<Value> {
        let node = &mut self.region.locals[local.0];
        if node.refined {
            self.region.read_refined(Some(local));
        }
        self.region.locals[local.0].value
    }

    /// Whether a definition is stated or known to be an action: one that
    /// is not decided yet is read as none.
    pub(crate) fn is_action(&self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => {
                self.region.read_position();
                work.acts(global.member)
                    .is_some_and(luminus_terms::Acts::is_action)
            }
            Some(block) => block
                .acts(global.member)
                .is_some_and(luminus_terms::Acts::is_action),
        }
    }

    /// Whether a definition is a function the checker runs: its body is
    /// a function of that kind, which the function states whatever way
    /// its declared type is written. O(1), and nothing is evaluated.
    pub fn runs_in_checker(&self, work: &TermBuilder<'s>, mention: crate::value::Mention) -> bool {
        let Some((_, body)) = self
            .declaration(work, mention.global())
            .and_then(Declaration::definition)
        else {
            return false;
        };
        matches!(
            self.form(work, mention.reading(), body).function(),
            Some((
                luminus_terms::Kinded::Is(luminus_terms::Kind::Checked),
                _,
                _
            ))
        )
    }

    /// Whether a member is stated to give a proof at any arguments. O(1).
    #[inline]
    pub fn gives_proof(&self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => work.gives_proof(global.member),
            Some(block) => block.gives_proof(global.member),
        }
    }

    /// Whether a definition is stated to unfold only on closed arguments
    /// (`language/theory.md`, Conversion and equality). O(1).
    #[inline]
    pub fn only_when_closed(&self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => work.only_when_closed(global.member),
            Some(block) => block.only_when_closed(global.member),
        }
    }

    /// Whether values mention no variable and no unknown as they stand,
    /// nothing computed: a literal, a former or a constructor, a tuple or
    /// a call of a member on such values, a binding of one, and a
    /// suspension, a closure or a `match` that waits whose environment
    /// holds only such values. A variable, an unknown and any other form
    /// answer no, which may be wrong only that way: a rule that compares
    /// computes what is suspended and asks again (`Check::is_closed`).
    ///
    /// Time and space: O(the values reached), each once, on a stack of
    /// its own.
    pub(crate) fn closed_as_they_stand(&mut self, arguments: Arguments) -> Result<bool, Wrong> {
        use crate::value::Elimination;
        let mut stack = Vec::new();
        let mut seen: Set<Value> = Set::default();
        let environment = |region: &crate::value::Region,
                           stack: &mut Vec<Value>,
                           mut at: Environment|
         -> Result<(), Wrong> {
            while let Some(frame) = at.frame {
                for position in 0..at.visible {
                    stack.push(
                        region
                            .frame_value(frame, position)
                            .ok_or(Wrong::malformed())?,
                    );
                }
                at = region.frames[frame.0].parent;
            }
            Ok(())
        };
        let push = |region: &crate::value::Region,
                    stack: &mut Vec<Value>,
                    given: Arguments|
         -> Result<(), Wrong> {
            for value in region.arguments(given) {
                stack.push(value.ok_or(Wrong::malformed())?);
            }
            Ok(())
        };
        push(&self.region, &mut stack, arguments)?;
        while let Some(value) = stack.pop() {
            if !seen.insert(value) {
                continue;
            }
            match value {
                Value::Literal(_) | Value::Sort(..) => {}
                Value::Rigid(rigid) => {
                    if let Some(given) = self.region.rigids[rigid.0].arguments {
                        push(&self.region, &mut stack, given)?;
                    }
                }
                Value::Tuple(tuple) => {
                    push(&self.region, &mut stack, self.region.tuples[tuple.0].fields)?;
                }
                Value::Constructed(constructed) => {
                    let node = self.region.constructeds[constructed.0];
                    push(&self.region, &mut stack, node.arguments)?;
                }
                Value::Local(local) => match self.opened_local(local) {
                    Some(bound) => stack.push(bound),
                    None => return Ok(false),
                },
                Value::Suspended(suspended) => {
                    let node = self.region.suspensions[suspended.0];
                    match node.forced {
                        Some(forced) => stack.push(forced),
                        None => environment(&self.region, &mut stack, node.closure.environment)?,
                    }
                }
                Value::Function(closure)
                | Value::FunctionType(closure)
                | Value::TupleType(closure) => {
                    let environment_of = self.region.closures[closure.0].environment;
                    environment(&self.region, &mut stack, environment_of)?;
                }
                Value::Neutral(start) => {
                    let mut at = Some(start);
                    while let Some(here) = at {
                        let node = self.region.neutrals[here.0];
                        match node.elimination {
                            None => {}
                            Some(Elimination::Apply(given)) => {
                                push(&self.region, &mut stack, given)?
                            }
                            Some(Elimination::Project(_)) => {}
                            Some(Elimination::Case(closure, _)) => {
                                let environment_of = self.region.closures[closure.0].environment;
                                environment(&self.region, &mut stack, environment_of)?;
                            }
                            Some(Elimination::Address(..)) => return Ok(false),
                        }
                        if node.of.is_none() {
                            match node.head {
                                Head::Definition(_) | Head::Member(_) => {}
                                Head::Local(local) => stack.push(Value::Local(local)),
                                Head::Unknown(_)
                                | Head::Cast(_)
                                | Head::Ap(_)
                                | Head::Decided(_)
                                | Head::Unopened(_)
                                | Head::Join(..) => return Ok(false),
                            }
                        }
                        at = node.of;
                    }
                }
                Value::Unknown(_) | Value::Over(_) => return Ok(false),
            }
        }
        Ok(true)
    }

    /// A reading of a block that no block of the program imports: the
    /// types the rules write themselves (`equality.rs`). The block is one
    /// source of the check, however often it is asked. O(those blocks),
    /// which are a handful.
    pub fn reading_of(&mut self, block: &'s Arc<Block>) -> Result<Instance, Wrong> {
        let address = Arc::as_ptr(block);
        let known = self.own_blocks.iter().find(|own| own.0 == address);
        let source = match known {
            Some(&(_, source)) => source,
            None => {
                let source = Source(self.sources.len() as u32);
                self.sources.push(SourceNode {
                    block: Some(block),
                    resolved: Vec::new(),
                });
                self.own_blocks.push((address, source));
                source
            }
        };
        let root = self.root;
        self.instance_under(root, None, source)
    }

    /// The block of a source; none for the block in work.
    #[inline]
    pub fn block_at(&self, source: Source) -> Option<&'s Arc<Block>> {
        self.sources[source.0 as usize].block
    }

    /// The block of a member; none for the block in work.
    #[inline]
    pub fn block_of(&self, global: Global) -> Option<&'s Arc<Block>> {
        self.sources[global.source.0 as usize].block
    }

    /// The mention an instance is read under; none for the block in work.
    #[inline]
    pub fn under(&self, instance: Instance) -> Option<(Instance, Option<Site>)> {
        self.region.instances[instance.0].under
    }

    pub fn form<'a>(
        &self,
        work: &'a TermBuilder<'s>,
        instance: Instance,
        term: Term,
    ) -> Form<'a, Unknown>
    where
        's: 'a,
    {
        match self.block(instance) {
            None => work.form(term),
            Some(block) => block.form(term).with_unknown(|never| match never {}),
        }
    }

    /// The case at a cursor of the sequence of a closure, or the
    /// `match` a closure is. O(1).
    pub fn case_at<'a>(
        &self,
        work: &'a TermBuilder<'s>,
        closure: ClosureNode,
        cursor: u32,
    ) -> Result<CaseAt<'a>, Wrong>
    where
        's: 'a,
    {
        self.form(work, closure.instance, closure.term)
            .case_at(cursor)
            .ok_or(Wrong::malformed())
    }

    /// The kind of a function or of a function type, how many binders it
    /// has, and its body or its result. A tuple type has its fields for
    /// binders and nothing under them.
    pub fn shape(
        &self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
    ) -> Result<(Kinded<Unknown>, usize, Option<Term>), Wrong> {
        match self.form(work, closure.instance, closure.term) {
            Form::TupleType { binders } => Ok((Kinded::Is(Kind::Runs), binders.len(), None)),
            Form::FunctionType {
                kind,
                binders,
                result: inside,
            }
            | Form::Function {
                kind,
                binders,
                body: inside,
            } => Ok((kind, binders.len(), Some(inside))),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => Err(Wrong::malformed()),
        }
    }

    pub fn binder(
        &self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        position: usize,
    ) -> Result<Binder, Wrong> {
        match self.form(work, closure.instance, closure.term) {
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders }
                if position < binders.len() =>
            {
                Ok(binders.get(position))
            }
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => Err(Wrong::malformed()),
        }
    }

    /// The text of a name of the block a closure reads.
    pub fn text<'a>(
        &self,
        work: &'a TermBuilder<'s>,
        closure: ClosureNode,
        name: luminus_terms::Name,
    ) -> &'a str
    where
        's: 'a,
    {
        match self.block(closure.instance) {
            None => work.text(name),
            Some(block) => block.text(name),
        }
    }

    /// The case at a cursor of a sequence stopped there taken at the value
    /// of a constructor of a number over `fields` fields: its branch, or
    /// the rest of its sequence, or its default branch. A branch of its
    /// own, or its rest, that binds another number of fields than the
    /// value gives is malformed, as the value is of another type than the
    /// case takes apart. O(1) beside what the arm computes.
    ///
    /// # Errors
    ///
    /// `Malformed` for such an arm, and at the bound of the check.
    pub fn case_taken(
        &mut self,
        work: &TermBuilder<'s>,
        (stopped, cursor): (crate::value::Closure, u32),
        (number, fields): (ConstructorNumber, usize),
        value: Value,
    ) -> Result<Value, Wrong> {
        let closure = self.region.closures[stopped.0];
        let binds = match self.case_at(work, closure, cursor)?.taker(number) {
            Taker::Rest(rest) => Some(rest.names.len() - rest.hypotheses.len()),
            Taker::Own(branch) => Some(self.branch_form(work, closure.instance, branch).fields()),
            // The default branch binds no field, whatever the value gives.
            Taker::Default(_) | Taker::Unreached => None,
        };
        if binds.is_some_and(|binds| binds != fields) {
            return Err(Wrong::malformed());
        }
        self.eliminate_value(work, value, Elimination::Case(stopped, cursor))
    }

    /// The arms of the case at a cursor of the sequence of a closure, or
    /// of the `match` a closure is (`CaseArms`). The proof a case on a
    /// quotient holds is no arm of these: no value reads it. O(the
    /// branches).
    pub fn case_arms(
        &self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        cursor: u32,
    ) -> Result<CaseArms, Wrong> {
        let case = self.case_at(work, closure, cursor)?;
        let mut named: Vec<(ConstructorNumber, usize)> = case
            .own()
            .map(|(number, branch)| {
                let form = self.branch_form(work, closure.instance, branch);
                (number, form.fields())
            })
            .collect();
        if let Some(rest) = case.rest() {
            let at = named.partition_point(|(number, _)| *number < rest.constructor);
            let fields = rest.names.len() - rest.hypotheses.len();
            named.insert(at, (rest.constructor, fields));
        }
        Ok(CaseArms {
            named,
            motive: case.motive(),
            default: case.default(),
        })
    }

    /// The body of a branch of the case at a cursor of the sequence of a
    /// closure, or of the `match` a closure is, at values for the names it
    /// binds.
    #[inline]
    pub fn enter_branch(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        branch: luminus_terms::Branch,
        values: &[Value],
    ) -> Result<Value, Wrong> {
        let body = self.branch_body(work, closure, branch, values)?;
        self.evaluate(work, body.instance, body.term, body.environment)
    }

    /// The body of a branch of the case at a cursor of the sequence of a
    /// closure, or of the `match` a closure is, with the environment of
    /// values for the fields it binds and of new variables for its
    /// hypotheses, not evaluated.
    pub fn branch_body(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        branch: luminus_terms::Branch,
        values: &[Value],
    ) -> Result<ClosureNode, Wrong> {
        let form = self.branch_form(work, closure.instance, branch);
        if form.names.len() - form.hypotheses.len() != values.len() {
            return Err(Wrong::malformed());
        }
        let given = self.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.region.give(given, position as u32, *value);
        }
        let environment =
            self.under_names(work, closure.instance, closure.environment, given, form)?;
        Ok(ClosureNode {
            instance: closure.instance,
            term: form.body,
            environment,
        })
    }

    /// The environment of the body of a branch: its fields, which are in
    /// the region from `fields` on, then its hypotheses. A branch with no
    /// hypothesis has its frame over the fields where they are. One with
    /// some has a frame of its own: the fields copied, then for each
    /// hypothesis a new variable of the type the branch states, which is
    /// evaluated only where a rule asks it. A hypothesis is a proof, so
    /// which variable stands for it changes no comparison.
    ///
    /// Time and space: O(1) with no hypothesis, else O(the names).
    pub fn under_names(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        outside: Environment,
        fields: Arguments,
        form: luminus_terms::BranchForm<'_>,
    ) -> Result<Environment, Wrong> {
        let names = form.names.len() as u32;
        let count = names - form.hypotheses.len() as u32;
        if form.hypotheses.is_empty() {
            let frame = self.region.frame_over(outside, fields);
            return Ok(Environment::of(outside, frame, count));
        }
        let frame = self.region.frame(outside, names as usize);
        for field in 0..count {
            let value = self
                .region
                .argument(fields, field)
                .ok_or(Wrong::malformed())?;
            self.region.give_in_frame(frame, field, value);
        }
        self.hypotheses(work, instance, outside, frame, count, form.hypotheses)?;
        Ok(Environment::of(outside, frame, names))
    }

    /// Gives the values of a frame after its first `before` a new
    /// variable for each hypothesis, of the type stated for it under the
    /// values before it.
    pub(crate) fn hypotheses(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        outside: Environment,
        frame: crate::value::Frame,
        before: u32,
        types: luminus_terms::Terms<'_>,
    ) -> Result<(), Wrong> {
        for (position, type_) in types.iter().enumerate() {
            let at = before + position as u32;
            let inside = Environment::of(outside, frame, at);
            let type_ = self.argument(work, instance, type_, inside)?;
            let variable = self.region.local(type_);
            self.region.give_in_frame(frame, at, variable.into());
        }
        Ok(())
    }

    /// The value of a branch of the block in work at values for its
    /// fields, with new variables for its hypotheses.
    pub fn branch_at(
        &mut self,
        work: &TermBuilder<'s>,
        branch: luminus_terms::Branch,
        environment: Environment,
        fields: &[Value],
    ) -> Result<Value, Wrong> {
        let instance = self.root;
        let form = self.branch_form(work, instance, branch);
        if form.fields() != fields.len() {
            return Err(Wrong::malformed());
        }
        let given = self.region.reserve(fields.len());
        for (position, value) in fields.iter().enumerate() {
            self.region.give(given, position as u32, *value);
        }
        let inside = self.under_names(work, instance, environment, given, form)?;
        self.evaluate(work, instance, form.body, inside)
    }

    /// The free range of the term of a closure.
    #[inline]
    pub(crate) fn free_range(&self, work: &TermBuilder<'s>, closure: ClosureNode) -> Depth {
        match self.block(closure.instance) {
            None => work.free_range(closure.term),
            Some(block) => block.free_range(closure.term),
        }
    }

    /// Whether two closures read one term of one block.
    #[inline]
    pub fn same_term(&self, left: ClosureNode, right: ClosureNode) -> bool {
        let source = |closure: ClosureNode| self.region.instances[closure.instance.0].source;
        left.term == right.term && self.same_block(source(left), source(right))
    }

    /// What tells the block of a source apart from every other block:
    /// two sources of one block have one key, as `same_block` has it.
    /// The key is the place of the block and orders nothing; zero for the
    /// block in work. O(1).
    #[inline]
    pub fn block_key(&self, source: Source) -> usize {
        match self.sources[source.0 as usize].block {
            None => 0,
            Some(block) => Arc::as_ptr(block) as usize,
        }
    }

    #[inline]
    pub(crate) fn same_block(&self, left: Source, right: Source) -> bool {
        match (
            self.sources[left.0 as usize].block,
            self.sources[right.0 as usize].block,
        ) {
            (None, None) => true,
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }

    /// Whether a member is of the block in work.
    #[inline]
    pub fn own(&self, global: Global) -> bool {
        self.sources[global.source.0 as usize].block.is_none()
    }

    #[inline]
    pub fn same_global(&self, left: Global, right: Global) -> bool {
        left.member == right.member && self.same_block(left.source, right.source)
    }

    /// The member a mention names. O(1); the first reading of a slot of a
    /// block's imports adds the block it names to those of the check.
    #[inline]
    // tidy(decides global): the result type of a function, no member paired
    pub fn resolve(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        target: Target,
    ) -> Global {
        let source = self.region.instances[instance.0].source;
        self.resolve_in(work, source, target)
    }

    /// The member a target of a block names, the block read as its
    /// source. O(1) once resolved.
    // tidy(decides global): the member a target of a block names
    pub(crate) fn resolve_in(
        &mut self,
        work: &TermBuilder<'s>,
        source: Source,
        target: Target,
    ) -> Global {
        let import = match target {
            Target::Own(member) => return Global { source, member },
            Target::Imported(import) => import,
        };
        let node = &self.sources[source.0 as usize];
        if let Some(Some(global)) = node.resolved.get(import.index()) {
            return *global;
        }
        let (block, member) = match node.block {
            None => luminus_terms::Imports::imported(work, import),
            Some(block) => {
                let block: &'s Block = block;
                block.imported(import)
            }
        };
        let global = Global {
            source: Source(self.sources.len() as u32),
            member,
        };
        self.sources.push(SourceNode {
            block: Some(block),
            resolved: Vec::new(),
        });
        let resolved = &mut self.sources[source.0 as usize].resolved;
        if resolved.len() <= import.index() {
            resolved.resize(import.index() + 1, None);
        }
        resolved[import.index()] = Some(global);
        global
    }

    /// What a member is. Every read of a member of another block goes
    /// through here and `constructors`.
    #[inline]
    pub fn declaration(&self, work: &TermBuilder<'s>, global: Global) -> Option<Declaration> {
        match self.sources[global.source.0 as usize].block {
            None => {
                self.region.read_position();
                self.declared_here(work, global.member)
            }
            Some(block) => block.declaration(global.member),
        }
    }

    #[inline]
    pub fn constructors(
        &self,
        work: &TermBuilder<'s>,
        former: Global,
    ) -> Vec<luminus_terms::Member> {
        match self.sources[former.source.0 as usize].block {
            None => work.constructors(former.member).to_vec(),
            Some(block) => block.constructors(former.member).to_vec(),
        }
    }

    /// The constructors of a former, each a member of its block.
    /// O(the constructors).
    #[inline]
    // tidy(decides global): the constructors a former's declaration names
    pub fn constructor_globals(&self, work: &TermBuilder<'s>, former: Global) -> Vec<Global> {
        self.constructors(work, former)
            .into_iter()
            .map(|member| Global {
                source: former.source,
                member,
            })
            .collect()
    }

    /// The former of a constructor, a member of its block; none for a
    /// member that is no constructor. O(1).
    #[inline]
    // tidy(decides global): the former a constructor's declaration names
    pub fn former_of(&mut self, work: &TermBuilder<'s>, constructor: Global) -> Option<Global> {
        self.declaration(work, constructor)?
            .constructor()
            .map(|(_, former, _, _)| Global {
                source: constructor.source,
                member: former,
            })
    }

    #[inline]
    pub fn height(&self, work: &TermBuilder<'s>, global: Global) -> u32 {
        match self.sources[global.source.0 as usize].block {
            None => work.height(global.member),
            Some(block) => block.height(global.member),
        }
    }

    /// The declared type of a member as a mention reads it.
    pub fn declared_type(
        &mut self,
        work: &TermBuilder<'s>,
        mention: Mention,
    ) -> Result<Value, Wrong> {
        let declaration = self
            .declaration(work, mention.global())
            .ok_or(Wrong::Undeclared)?;
        self.evaluate(
            work,
            mention.reading(),
            declaration.type_(),
            Environment::EMPTY,
        )
    }

    /// The declared type of a member a rule mentions at no site
    /// (`by_rule`).
    #[inline]
    pub fn type_by_rule(&mut self, work: &TermBuilder<'s>, global: Global) -> Result<Value, Wrong> {
        let mention = self.by_rule(global)?;
        self.declared_type(work, mention)
    }

    pub fn lookup(
        &self,
        mut environment: Environment,
        mut variable: Index,
    ) -> Result<Value, Wrong> {
        loop {
            let at = environment.frame.ok_or(Wrong::malformed())?;
            let frame = self.region.frames[at.0];
            match variable.among(environment.visible) {
                Among::Binder(position) => {
                    return self
                        .region
                        .frame_value(at, position)
                        .ok_or(Wrong::malformed());
                }
                Among::Outside(outside) => variable = outside,
            }
            environment = frame.parent;
        }
    }

    /// An environment with the value at `index` replaced: the frames from
    /// the innermost to the one that holds it are copied, and the frames
    /// outside it are shared. O(the values of the frames copied).
    pub fn replaced(
        &mut self,
        environment: Environment,
        variable: Index,
        value: Value,
    ) -> Result<Environment, Wrong> {
        // The environments down to the one whose frame holds the
        // variable, each with the position it replaces, if it is that one.
        let mut copied = Vec::new();
        let (mut at, mut variable) = (environment, variable);
        loop {
            let frame = self.region.frames[at.frame.ok_or(Wrong::malformed())?.0];
            match variable.among(at.visible) {
                Among::Binder(position) => {
                    copied.push((at, Some(position)));
                    break;
                }
                Among::Outside(outside) => variable = outside,
            }
            copied.push((at, None));
            at = frame.parent;
        }
        let mut parent = self.region.frames[at.frame.ok_or(Wrong::malformed())?.0].parent;
        for (environment, position) in copied.into_iter().rev() {
            let old = environment.frame.ok_or(Wrong::malformed())?;
            let frame = self.region.frame(parent, environment.visible as usize);
            for offset in 0..environment.visible {
                let kept = match position {
                    Some(position) if position == offset => value,
                    _ => self
                        .region
                        .frame_value(old, offset)
                        .ok_or(Wrong::malformed())?,
                };
                self.region.give_in_frame(frame, offset, kept);
            }
            parent = Environment::of(parent, frame, environment.visible);
        }
        Ok(parent)
    }

    /// An environment without its `under` innermost values. O(1) for each
    /// frame it leaves. Where it takes every visible value of a frame the
    /// answer is the environment outside that frame, which is the same
    /// scope (`Environment::of`).
    pub fn outside(
        &self,
        mut environment: Environment,
        mut under: u32,
    ) -> Result<Environment, Wrong> {
        while under >= environment.visible && under > 0 {
            under -= environment.visible;
            environment = self.region.frames[environment.frame.ok_or(Wrong::malformed())?.0].parent;
        }
        environment.visible -= under;
        Ok(environment)
    }

    pub fn evaluate(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        term: Term,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        let closure = ClosureNode {
            instance,
            term,
            environment,
        };
        // A rule that asks a term outside a run reads its one value, as
        // an argument is read: forced once, and given back from its cell
        // after (`Region::suspended`).
        if self.running
            || !self.takes(Shortcut::Values)
            || !makes_a_node(self.form(work, instance, term))
        {
            return self.machine(work, None, Control::Enter(closure));
        }
        let suspended = self.suspension(closure);
        let node = self.region.suspensions[suspended.0];
        // A value whose head is an unknown is that unknown, which reads
        // its solution wherever a rule reads the head (`forced`,
        // `force`), as a value a frame was given before the unknown was
        // solved does: the value forced before a solution is the value
        // after it.
        if let Some(forced) = node.forced {
            return Ok(forced);
        }
        let forced = Pending::Forced {
            suspended,
            since: self.region.since(),
        };
        self.machine(work, Some(forced), Control::Enter(closure))
    }

    /// The one suspension of a term in an environment, made where there
    /// is none. O(1) expected.
    fn suspension(&mut self, closure: ClosureNode) -> Suspended {
        let key = (closure.instance, closure.term, closure.environment);
        if let Some(suspended) = self.region.suspended.get(key) {
            return suspended;
        }
        let suspended = Suspended(self.region.suspensions.push(SuspensionNode {
            closure,
            forced: None,
        }));
        self.region.suspended.insert(key, suspended);
        suspended
    }

    /// A term that stands where its value is read at once, the subject
    /// of a projection, the function of a call, the scrutinee of a
    /// `match`: the suspension that a part or a rule made of it in the
    /// same environment, where there is one, and otherwise the term to
    /// enter. A chain `s.f(1).f(1)...` whose every level a rule typed is
    /// so evaluated once, not once a level. Nothing is made here, so a
    /// run costs one lookup for such a term and holds nothing more.
    fn held_or_entered(&mut self, work: &TermBuilder<'s>, closure: ClosureNode) -> Control {
        if self.takes(Shortcut::Values)
            && makes_a_node(self.form(work, closure.instance, closure.term))
            && let Some(suspended) =
                self.region
                    .suspended
                    .get((closure.instance, closure.term, closure.environment))
        {
            return Control::Return(Value::Suspended(suspended));
        }
        Control::Enter(closure)
    }

    /// Runs the machine from one control until what it pushed is gone,
    /// `first` being pushed before anything. What it refuses leaves the
    /// stack as it found it.
    fn machine(
        &mut self,
        work: &TermBuilder<'s>,
        first: Option<Pending>,
        control: Control,
    ) -> Result<Value, Wrong> {
        let base = self.pending.len();
        let outermost = !self.running;
        if outermost {
            self.running = true;
            self.region.run_begins();
            self.alive = 0;
            self.dropped = 0;
        }
        self.pending.extend(first);
        let mut result = self.turns(work, base, outermost, control);
        if result.is_err() {
            self.pending.truncate(base);
        }
        if outermost {
            self.running = false;
            // What the run made decides, and not what it still holds:
            // what is left for the checks after it is then the same
            // however often it collected on the way.
            if let Ok(value) = &mut result
                && self.region.young_nodes() + self.dropped > self.bounds.after
            {
                let mut control = Control::Deliver(*value);
                self.collect(&mut control);
                if let Control::Deliver(moved) = control {
                    *value = moved;
                }
            }
            self.region.run_ends();
        }
        result
    }

    /// Drops what the run in work made and nothing reaches
    /// (`collect.rs`). The control and the stack of the machine are all
    /// a run holds between two turns.
    fn collect(&mut self, control: &mut Control) {
        let mut pending = std::mem::take(&mut self.pending);
        let made = self.region.young_nodes();
        self.region.collect(&mut |visitor| {
            control.each(visitor);
            for waiting in &mut pending {
                waiting.each(visitor);
            }
        });
        self.pending = pending;
        self.alive = self.region.young_nodes();
        self.dropped += made - self.alive;
    }

    /// The bytes the check holds in its region and on the stack of the
    /// machine.
    fn held(&self) -> usize {
        self.region.bytes() + self.pending.len() * size_of::<Pending>()
    }

    /// At the head of a turn of the outermost run: collects where the
    /// young part grew past what the last collection left, and refuses
    /// where the check holds more than its bound after a collection.
    /// The bound is asked at turns that do not depend on when a
    /// collection runs, and always after one, so what is refused does
    /// not depend on it either.
    fn collect_at(&mut self, turn: u32, control: &mut Control) -> Result<(), Wrong> {
        // tidy(constant): tuning: how often the bound of space is asked, which refuses the same at
        // any spacing since it is asked again after each collection
        const EVERY: u32 = 256;
        let over = turn.is_multiple_of(EVERY) && self.held() > self.bounds.space();
        let due = self.bounds.during == 0
            || (turn.is_multiple_of(EVERY)
                && self.region.young_nodes() >= self.bounds.during.max(4 * self.alive));
        if over || due {
            self.collect(control);
        }
        if over && self.held() > self.bounds.space() {
            return Err(Wrong::Bound(crate::limits::Budget::Space));
        }
        Ok(())
    }

    /// The loop of the machine. A neutral whose head does not open is
    /// its own answer.
    fn turns(
        &mut self,
        work: &TermBuilder<'s>,
        base: usize,
        outermost: bool,
        mut control: Control,
    ) -> Result<Value, Wrong> {
        let mut turn = 0u32;
        loop {
            // A value moves only here, where no turn is in work, and
            // only in the outermost run: a nested one is inside a turn.
            if outermost {
                turn = turn.wrapping_add(1);
                self.collect_at(turn, &mut control)?;
            }
            control = match control {
                Control::Enter(closure) => self.enter(work, closure)?,
                Control::Unfold(neutral) => {
                    let since = self.region.since();
                    self.unfold(work, neutral, 0, true, since)?
                }
                Control::Return(value) => match self.pending.last() {
                    Some(top) if self.pending.len() > base && top.reads() => {
                        self.forced(work, value)?
                    }
                    _ => Control::Deliver(value),
                },
                Control::Deliver(value) => {
                    if self.pending.len() == base {
                        return Ok(value);
                    }
                    let top = self.pending.pop().ok_or(Wrong::malformed())?;
                    self.resume(work, top, value)?
                }
                Control::Kept(neutral) => {
                    if self.pending.len() == base {
                        return Ok(Value::Neutral(neutral));
                    }
                    match self.pending.pop().ok_or(Wrong::malformed())? {
                        Pending::Opened { neutral: outer, .. } => Control::Kept(outer),
                        Pending::Opening { .. } => Control::Deliver(Value::Neutral(neutral)),
                        top @ (Pending::Eliminate(_)
                        | Pending::Statement { .. }
                        | Pending::Forced { .. }
                        | Pending::Solved(_)
                        | Pending::Weak { .. }
                        | Pending::Through { .. }
                        | Pending::Unfolded { .. }
                        | Pending::Piece { .. }
                        | Pending::Operand { .. }
                        | Pending::Forcing) => self.resume(work, top, Value::Neutral(neutral))?,
                    }
                }
            };
        }
    }

    /// One step of a term: its value, or what it waits for pushed and
    /// the term to go on with.
    fn enter(&mut self, work: &TermBuilder<'s>, closure: ClosureNode) -> Result<Control, Wrong> {
        self.step()?;
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let inside = |term| ClosureNode {
            instance,
            term,
            environment,
        };
        let value = match self.form(work, instance, term) {
            Form::Variable(index) => self.lookup(environment, index)?,
            Form::Mention(target, site) => self.mention(work, instance, target, site)?,
            Form::Sort(class, site) => Value::Sort(
                class,
                match site {
                    Some(site) => self.sort_level(work, instance, site)?,
                    None => crate::levels::Found::LOWEST,
                },
            ),
            Form::FunctionType { .. } => Value::FunctionType(self.region.closure(closure)),
            Form::Function { .. } => Value::Function(self.region.closure(closure)),
            Form::TupleType { .. } => Value::TupleType(self.region.closure(closure)),
            Form::Tuple { fields } => {
                let given = self.region.reserve(fields.len());
                for (position, field) in fields.iter().enumerate() {
                    let value = self.argument(work, instance, field, environment)?;
                    self.region.give(given, position as u32, value);
                }
                self.region.tuple(given)
            }
            Form::Projection { value, field } => {
                self.pending
                    .push(Pending::Eliminate(Elimination::Project(field)));
                return Ok(self.held_or_entered(work, inside(value.term())));
            }
            Form::Primitive { type_, primitive } => match primitive {
                Primitive::FieldAddress {
                    constructor,
                    field,
                    address,
                } => {
                    let type_ = self.region.closure(inside(type_));
                    let at = crate::value::FieldAt { constructor, field };
                    self.pending.push(Pending::Eliminate(Elimination::Address(
                        type_,
                        crate::value::Addressed::Field(at),
                    )));
                    return Ok(Control::Enter(inside(address.term())));
                }
                // The value in a cell read for its tag is the value.
                Primitive::Tag { value, .. } => return Ok(Control::Enter(inside(value.term()))),
                // The view of an address keeps its type and its values.
                Primitive::View { address, values } => {
                    let type_ = self.region.closure(inside(type_));
                    let given = self.region.reserve(values.len());
                    for (position, value) in values.iter().enumerate() {
                        let value = self.argument(work, instance, value.term(), environment)?;
                        self.region.give(given, position as u32, value);
                    }
                    self.pending.push(Pending::Eliminate(Elimination::Address(
                        type_,
                        crate::value::Addressed::View(given),
                    )));
                    return Ok(Control::Enter(inside(address.term())));
                }
                Primitive::Array { .. } | Primitive::RepeatedArray { .. } => {
                    self.array_at(work, closure, Copies::AsItStands)?
                }
                // A list of cells seen as an array is that list, where a
                // rule that compares opens it: a cast from the array type
                // to itself, which keeps how it was written.
                Primitive::Sized {
                    cells,
                    proof,
                    statement,
                } => {
                    let type_ = self.argument(work, instance, type_, environment)?;
                    let node = crate::value::CastNode {
                        from: type_,
                        to: type_,
                        value: self.argument(work, instance, cells.term(), environment)?,
                        proof: Some(self.argument(work, instance, proof, environment)?),
                        seen: Some(crate::value::Seen::Sized(self.argument(
                            work,
                            instance,
                            statement.term(),
                            environment,
                        )?)),
                    };
                    self.region.cast(node)
                }
                // A move of tokens nothing opens.
                Primitive::Cut { .. }
                | Primitive::CutThrough { .. }
                | Primitive::Mend { .. }
                | Primitive::MendThrough { .. }
                | Primitive::Viewed { .. } => {
                    let closure = self.region.closure(inside(term));
                    self.region.neutral(Head::Unopened(closure), None, None)
                }
            },
            Form::Sequence { statements, result } => {
                let frame = self.names(environment, statements.slots());
                let sequence = (closure, statements, result);
                return self.sequence_from(work, sequence, frame, 0, None, None);
            }
            // The value a `match` takes apart is read at once, and the
            // `match` is taken up with it.
            Form::Match(case) => {
                self.pending.push(Pending::Statement {
                    closure,
                    names: None,
                    given: 0,
                    cursor: 0,
                    slots: 0,
                    reads: true,
                });
                return Ok(self.held_or_entered(
                    work,
                    ClosureNode {
                        term: case.scrutinee.term(),
                        ..closure
                    },
                ));
            }
            Form::Number {
                type_,
                negative,
                magnitude,
            } => {
                let magnitude = self.magnitude(magnitude)?;
                // A number whose type is the `Natural` itself is of it;
                // any other is an integer of a fixed type, which its
                // rule checked.
                let natural = match self.form(work, instance, type_).mention() {
                    Some((target, site)) => {
                        let global = self.resolve(work, instance, target);
                        (self.known(work, global) == Some(Known::Natural)).then_some((target, site))
                    }
                    None => None,
                };
                match natural {
                    Some((target, site)) => {
                        let Value::Rigid(of) = self.mention(work, instance, target, site)? else {
                            return Err(Wrong::malformed());
                        };
                        self.region.literal(LiteralNode::Natural { of, magnitude })
                    }
                    None => {
                        let of = self.argument(work, instance, type_, environment)?;
                        self.region.literal(LiteralNode::Word {
                            of,
                            negative,
                            magnitude,
                        })
                    }
                }
            }
            Form::Offset { type_, by, rest } => {
                let Some((target, site)) = self.form(work, instance, type_).mention() else {
                    return Err(Wrong::malformed());
                };
                let global = self.resolve(work, instance, target);
                if self.known(work, global) != Some(Known::Natural) {
                    return Err(Wrong::malformed());
                }
                let Value::Rigid(of) = self.mention(work, instance, target, site)? else {
                    return Err(Wrong::malformed());
                };
                let by = self.magnitude(by)?;
                let rest = self.argument(work, instance, rest, environment)?;
                self.region.literal(LiteralNode::Offset { of, by, rest })
            }
            Form::List { type_, items } => {
                let of = self
                    .written_known(work, instance, type_, environment, Known::List)?
                    .0;
                let given = self.region.reserve(items.len());
                for (position, item) in items.iter().enumerate() {
                    let value = self.argument(work, instance, item, environment)?;
                    self.region.give(given, position as u32, value);
                }
                self.region.literal(LiteralNode::List {
                    of,
                    items: ListItems::Each(given),
                })
            }
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                let node = crate::value::CastNode {
                    from: self.argument(work, instance, from, environment)?,
                    to: self.argument(work, instance, to, environment)?,
                    value: self.argument(work, instance, value, environment)?,
                    proof: Some(self.argument(work, instance, proof.term(), environment)?),
                    seen: None,
                };
                self.region.cast(node)
            }
            // A proof nothing opens.
            Form::Decided { .. } => {
                let closure = self.region.closure(inside(term));
                self.region.neutral(Head::Decided(closure), None, None)
            }
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => {
                let node = crate::value::ApNode {
                    family: self.argument(work, instance, family.term(), environment)?,
                    left: self.argument(work, instance, left, environment)?,
                    right: self.argument(work, instance, right, environment)?,
                    proof: self.argument(work, instance, proof.term(), environment)?,
                };
                self.region.ap(node)
            }
            Form::Unknown { unknown, under } => {
                let environment = self.outside(environment, under)?;
                match work.solution(unknown) {
                    Some(solution) => {
                        return Ok(Control::Enter(ClosureNode {
                            instance,
                            term: solution,
                            environment,
                        }));
                    }
                    None => {
                        let flexible = self.region.flexibles.push(FlexibleNode {
                            unknown,
                            environment,
                            solved: None,
                        });
                        Value::Unknown(Flexible(flexible))
                    }
                }
            }
            Form::Application {
                function,
                arguments,
            } => {
                let given = self.region.reserve(arguments.len());
                for (position, argument) in arguments.iter().enumerate() {
                    let value = self.argument(work, instance, argument, environment)?;
                    self.region.give(given, position as u32, value);
                }
                self.pending
                    .push(Pending::Eliminate(Elimination::Apply(given)));
                return Ok(self.held_or_entered(work, inside(function.term())));
            }
        };
        Ok(Control::Return(value))
    }

    /// The list of a list of cells seen as an array, alone, with nothing
    /// that eliminates it; none for any other value.
    pub fn sized_cells(&self, value: Value) -> Option<Value> {
        let neutral = value.as_it_stands().neutral()?;
        let node = self.region.neutrals[neutral.0];
        let (Some(cast), None, None) = (node.head.cast(), node.of, node.elimination) else {
            return None;
        };
        let cast = self.region.casts[cast.0];
        cast.seen.map(|_| cast.value)
    }

    /// One step of forcing a value that what waits on top reads: the
    /// value where nothing of it is suspended, or what computes it.
    fn forced(&mut self, work: &TermBuilder<'s>, value: Value) -> Result<Control, Wrong> {
        Ok(match value {
            Value::Suspended(suspended) => {
                let node = self.region.suspensions[suspended.0];
                match node.forced {
                    Some(forced) => Control::Return(forced),
                    None => {
                        self.pending.push(Pending::Forced {
                            suspended,
                            since: self.region.since(),
                        });
                        Control::Enter(node.closure)
                    }
                }
            }
            Value::Unknown(flexible) => match self.solving(work, flexible) {
                Some(control) => control,
                None => Control::Deliver(value),
            },
            Value::Neutral(neutral) if self.region.neutrals[neutral.0].head.unknown().is_some() => {
                Control::Unfold(neutral)
            }
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Neutral(_)
            | Value::Over(_)
            | Value::Literal(_) => Control::Deliver(value),
        })
    }

    /// The value of the solution of an unknown in its environment, kept
    /// once computed; none while it is not solved.
    fn solving(&mut self, work: &TermBuilder<'s>, flexible: Flexible) -> Option<Control> {
        let node = self.region.flexibles[flexible.0];
        if let Some(solved) = node.solved {
            return Some(Control::Return(solved));
        }
        let solution = work.solution(node.unknown)?;
        self.pending.push(Pending::Solved(flexible));
        Some(Control::Enter(ClosureNode {
            instance: self.root,
            term: solution,
            environment: node.environment,
        }))
    }

    /// Gives a value to what waited for it.
    fn resume(
        &mut self,
        work: &TermBuilder<'s>,
        waiting: Pending,
        value: Value,
    ) -> Result<Control, Wrong> {
        // A list seen as an array is that list to whatever takes it
        // apart: nothing compares to open it.
        if matches!(waiting, Pending::Eliminate(_) | Pending::Statement { .. })
            && let Some(cells) = self.sized_cells(value)
        {
            self.pending.push(waiting);
            return Ok(Control::Return(cells));
        }
        Ok(match waiting {
            Pending::Eliminate(Elimination::Apply(arguments)) => {
                self.apply(work, value, arguments)?
            }
            Pending::Eliminate(Elimination::Project(field)) => {
                Control::Return(self.field(work, value, field)?)
            }
            // The address of a field or a view is the address it is of
            // and a step: nothing opens it.
            Pending::Eliminate(elimination @ Elimination::Address(..)) => {
                Control::Return(self.eliminated(value, elimination)?)
            }
            Pending::Eliminate(Elimination::Case(stopped, cursor)) => {
                self.sequence_taken_up(work, stopped, cursor, value)?
            }
            Pending::Statement {
                closure,
                names,
                given,
                cursor,
                ..
            } => {
                let form = self.form(work, closure.instance, closure.term);
                if let Some(case) = form.case() {
                    self.match_taken(work, closure, case, value)?
                } else {
                    let Some((statements, result)) = form.sequence() else {
                        return Err(Wrong::malformed());
                    };
                    let sequence = (closure, statements, result);
                    let taken = Some(value);
                    self.sequence_from(work, sequence, names, given, Some(cursor), taken)?
                }
            }
            Pending::Forced { suspended, since } => {
                self.region.keep_forced(suspended, value, since);
                Control::Return(value)
            }
            Pending::Solved(flexible) => {
                self.region.solve(flexible, value);
                Control::Return(value)
            }
            Pending::Opened { neutral, since } => self.opened(neutral, value, since),
            Pending::Weak { neutral, start } => {
                let node = self.region.neutrals[neutral.0];
                match node.elimination {
                    Some(elimination) if node.of.map(Value::Neutral) != Some(value) => {
                        self.pending.push(Pending::Through { neutral, start });
                        self.pending.push(Pending::Eliminate(elimination));
                        Control::Deliver(value)
                    }
                    // Nothing of what it eliminates opened: it waits,
                    // while what it read holds.
                    _ => {
                        self.keep_waiting(work, neutral, start, false);
                        Control::Kept(neutral)
                    }
                }
            }
            Pending::Through { neutral, start } => {
                if !self.region.keep_read_weak_head(neutral, value, start) {
                    let reads = self.reads_since(work, start);
                    self.region.through.keep(neutral, value, reads);
                }
                Control::Return(value)
            }
            Pending::Unfolded { neutral, since } => {
                self.region.keep_step(neutral, value, since);
                Control::Return(value)
            }
            Pending::Opening { first, since } => match value.blocking() {
                crate::value::Blocking::OnAVariable(crate::value::StuckOn::Neutral(neutral)) => {
                    self.step()?;
                    let first = first.or(Some(neutral));
                    self.pending.push(Pending::Opening { first, since });
                    self.towards_weak_head(work, neutral)
                }
                crate::value::Blocking::OnAVariable(crate::value::StuckOn::Local(local)) => {
                    match self.opened_local(local) {
                        Some(opened) => {
                            self.step()?;
                            self.pending.push(Pending::Opening { first, since });
                            Control::Return(opened)
                        }
                        None => Control::Deliver(value),
                    }
                }
                crate::value::Blocking::Whole
                | crate::value::Blocking::OnAnUnknown
                | crate::value::Blocking::Suspended => {
                    if let Some(first) = first {
                        self.region.keep_weak_head(first, value, since);
                    }
                    Control::Deliver(value)
                }
            },
            Pending::Piece { neutral, measure } => {
                // An argument that waits on an unknown is no piece yet,
                // and may become one: the call waits on the unknown, so
                // what it comes to does not follow when it was solved.
                let unknown = self.flexible(value);
                if let Some(unknown) = unknown {
                    self.region.met(unknown);
                }
                let waits = self.region.piece_of(value).is_some() || unknown.is_some();
                match (waits, value.blocking()) {
                    (true, _) => Control::Kept(neutral),
                    // An argument that waits on a variable is no piece
                    // here, and may be one where a refinement gives the
                    // variable a value: the step goes past the variable,
                    // which is what it reads from where it begins.
                    (false, crate::value::Blocking::OnAVariable(_)) => {
                        let since = self.region.since();
                        self.region.passed_a_variable();
                        self.unfold(work, neutral, measure, false, since)?
                    }
                    (
                        false,
                        crate::value::Blocking::Whole
                        | crate::value::Blocking::OnAnUnknown
                        | crate::value::Blocking::Suspended,
                    ) => self.unfold(work, neutral, measure, false, self.region.since())?,
                }
            }
            Pending::Operand {
                neutral,
                opened,
                position: place,
                since,
            } => {
                let position = place.get();
                let call = self
                    .computed_call(work, neutral)
                    .ok_or(Wrong::malformed())?;
                // A number more than a value is opened through the
                // value too, so an operand is one closed part over what
                // is no number, however it was written.
                let at = Self::opened_at(&call, position);
                let written = self.operand(&call, at)?;
                let slots = Self::operand_at(&call, opened, at);
                if let Some(under) = self.operand_opened(work, slots, written, value)? {
                    self.pending.push(Pending::Operand {
                        neutral,
                        opened,
                        position: place,
                        since,
                    });
                    self.pending.push(self.opening());
                    return Ok(Control::Return(under));
                }
                // Where the operand the equations take apart waits, the
                // call waits on it: nothing else of it is opened.
                if position == 0 && self.waits_on_taken_apart(work, &call, opened) {
                    self.unfold(work, neutral, 0, false, self.region.since())?
                } else if position + 1 < Self::operands_read(&call) {
                    self.pending.push(Pending::Operand {
                        neutral,
                        opened,
                        position: place.next()?,
                        since,
                    });
                    self.pending.push(self.opening());
                    Control::Return(self.operand(&call, Self::opened_at(&call, position + 1))?)
                } else {
                    match self.operate(work, &call, opened)? {
                        Some(computed) => {
                            self.step()?;
                            self.region.keep_step(neutral, computed, since);
                            Control::Return(computed)
                        }
                        None => self.unfold(work, neutral, 0, false, self.region.since())?,
                    }
                }
            }
            Pending::Forcing => Control::Deliver(value),
        })
    }

    /// A frame for the names of a sequence, inside an environment; none
    /// for a sequence that binds none.
    fn names(&mut self, environment: Environment, slots: u32) -> Option<Frame> {
        (slots > 0).then(|| self.region.frame(environment, slots as usize))
    }

    /// A sequence from one of its statements on, the first where no
    /// cursor is given: each statement is evaluated into its names, and
    /// the result goes on. `closure` is the sequence in the environment
    /// around it, `frame` holds its names, of which `given` have their
    /// values, and `taken` is the value of the statement at `cursor`
    /// where it is known already, forced where the statement takes it
    /// apart. A statement whose value is not known waits for it on the
    /// machine's stack. A case that takes apart a value which waits stops
    /// the sequence there, as a neutral. A case whose value is of a
    /// constructor that is not its rest's ends the sequence in that
    /// branch.
    fn sequence_from(
        &mut self,
        work: &TermBuilder<'s>,
        (closure, statements, result): (ClosureNode, Statements<'_>, Term),
        frame: Option<Frame>,
        mut given: u32,
        cursor: Option<u32>,
        mut taken: Option<Value>,
    ) -> Result<Control, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let slots = statements.slots();
        let within = |given| match frame {
            Some(frame) => Environment::of(environment, frame, given),
            None => environment,
        };
        let mut cursor = cursor.map_or(statements.start(), |word| statements.at(word));
        while let Some((statement, next)) = statements.read(cursor) {
            let inside = within(given);
            let written = match statement {
                SequenceStatement::Bind { value, .. } => value,
                SequenceStatement::Open { value, .. } => value.term(),
                SequenceStatement::Case(take) => take.scrutinee.term(),
                // A join point is its head: nothing of it runs here. A
                // label's entry is the value of the sequence from here,
                // and a call of it goes on with the rest.
                SequenceStatement::Join { value, ends, .. } => {
                    let frame = frame.ok_or(Wrong::malformed())?;
                    let sequence = self.region.closure(ClosureNode {
                        instance,
                        term,
                        environment: inside,
                    });
                    let head = self
                        .region
                        .neutral(Head::Join(sequence, cursor.word()), None, None);
                    self.region.give_in_frame(frame, given, head);
                    given += 1;
                    if let luminus_terms::Ends::Rest(_) = ends {
                        return Ok(Control::Enter(ClosureNode {
                            instance,
                            term: value,
                            environment: Environment::of(environment, frame, given),
                        }));
                    }
                    cursor = next;
                    continue;
                }
            };
            let Some(value) = taken.take() else {
                // A statement that binds names for the next is a step.
                self.step()?;
                let reads = !statement.bind().is_some();
                self.pending.push(Pending::Statement {
                    closure,
                    names: frame,
                    given,
                    cursor: cursor.word(),
                    slots,
                    reads,
                });
                let at = ClosureNode {
                    instance,
                    term: written,
                    environment: inside,
                };
                // The value a case takes apart is read at once.
                return Ok(match statement.case() {
                    Some(_) => self.held_or_entered(work, at),
                    None => Control::Enter(at),
                });
            };
            match statement {
                SequenceStatement::Bind { .. } => {
                    let frame = frame.ok_or(Wrong::malformed())?;
                    self.region.give_in_frame(frame, given, value);
                    given += 1;
                }
                SequenceStatement::Join { .. } => return Err(Wrong::malformed()),
                SequenceStatement::Open { names, .. } => {
                    let fields = names.len() as u32;
                    for field in 0..fields {
                        let projected = self.field(work, value, field)?;
                        let frame = frame.ok_or(Wrong::malformed())?;
                        self.region.give_in_frame(frame, given + field, projected);
                    }
                    given += fields;
                }
                SequenceStatement::Case(take) => {
                    let (number, fields_given) = match self.taken(work, value)? {
                        Some(taken) => taken,
                        None => {
                            let stopped = self.region.closure(ClosureNode {
                                instance,
                                term,
                                environment: inside,
                            });
                            let waits = Elimination::Case(stopped, cursor.word());
                            return Ok(Control::Return(self.eliminated(value, waits)?));
                        }
                    };
                    if take.rest.constructor != number {
                        let taken = (number, fields_given);
                        let case = CaseAt::Statement(take);
                        return self.branch_entered(work, instance, case, inside, taken);
                    }
                    let rest = take.rest;
                    let fields = (rest.names.len() - rest.hypotheses.len()) as u32;
                    let of_fields = fields_given.first(fields).ok_or(Wrong::malformed())?;
                    let frame = frame.ok_or(Wrong::malformed())?;
                    for field in 0..fields {
                        let value = self.region.argument(of_fields, field);
                        let value = value.ok_or(Wrong::malformed())?;
                        self.region.give_in_frame(frame, given + field, value);
                    }
                    given += fields;
                    self.hypotheses(work, instance, environment, frame, given, rest.hypotheses)?;
                    given += rest.hypotheses.len() as u32;
                }
            }
            cursor = next;
        }
        if given != slots {
            return Err(Wrong::malformed());
        }
        Ok(Control::Enter(ClosureNode {
            instance,
            term: result,
            environment: within(slots),
        }))
    }

    /// A `match` taken up with the value it takes apart: the branch of
    /// its constructor, or, where the value is of none, the `match`
    /// stopped as a neutral over it. O(1) beside what the branch computes.
    fn match_taken(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        case: Case<'_>,
        value: Value,
    ) -> Result<Control, Wrong> {
        match self.taken(work, value)? {
            Some(taken) => {
                let case = CaseAt::Match(case);
                self.branch_entered(work, closure.instance, case, closure.environment, taken)
            }
            None => {
                let stopped = self.region.closure(closure);
                let waits = Elimination::Case(stopped, 0);
                Ok(Control::Return(self.eliminated(value, waits)?))
            }
        }
    }

    /// The branch a case takes for a value of the constructor of a number
    /// over its fields, entered in the environment of the case: the
    /// constructor's own, or the default. O(log branches).
    ///
    /// # Errors
    ///
    /// `Malformed` where nothing takes the constructor: the rule of the
    /// case found that no value of it reaches the case, and this one did.
    fn branch_entered(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        case: CaseAt<'_>,
        environment: Environment,
        (number, fields): (ConstructorNumber, Arguments),
    ) -> Result<Control, Wrong> {
        let branch = match case.taker(number) {
            Taker::Own(branch) | Taker::Default(branch) => branch,
            Taker::Rest(_) | Taker::Unreached => return Err(Wrong::malformed()),
        };
        let form = self.branch_form(work, instance, branch);
        Ok(Control::Enter(self.under_fields(
            work,
            instance,
            form,
            environment,
            fields,
        )?))
    }

    /// A sequence that stopped at a case, taken up now that the value the
    /// case takes apart is known. A value that is still of no constructor
    /// leaves the case where it stopped, a neutral over that value, with
    /// nothing of the sequence read or made: O(1). Otherwise the names
    /// bound before the case are copied into a frame of their own, since
    /// the frame they stand in may be taken up again at another value.
    /// O(those names) beside the statements that follow. A sequence with
    /// no names, and a `match`, are taken up where they stopped, with
    /// nothing made.
    fn sequence_taken_up(
        &mut self,
        work: &TermBuilder<'s>,
        stopped: crate::value::Closure,
        cursor: u32,
        value: Value,
    ) -> Result<Control, Wrong> {
        if self.taken(work, value)?.is_none() {
            let waits = Elimination::Case(stopped, cursor);
            return Ok(Control::Return(self.eliminated(value, waits)?));
        }
        let node = self.region.closures[stopped.0];
        let form = self.form(work, node.instance, node.term);
        if let Some(case) = form.case() {
            return self.match_taken(work, node, case, value);
        }
        let (statements, result) = form.sequence().ok_or(Wrong::malformed())?;
        let slots = statements.slots();
        if slots == 0 {
            let sequence = (node, statements, result);
            return self.sequence_from(work, sequence, None, 0, Some(cursor), Some(value));
        }
        let given = self.names_before(work, node, cursor)?;
        let (outside, frame) = self.names_copied(node.environment, given, slots)?;
        let closure = ClosureNode {
            environment: outside,
            ..node
        };
        let sequence = (closure, statements, result);
        self.sequence_from(
            work,
            sequence,
            Some(frame),
            given,
            Some(cursor),
            Some(value),
        )
    }

    /// A frame of `slots` names for a sequence taken up again, with the
    /// `given` names bound before copied into it, and the environment
    /// around the sequence: the names bound before stand in the frame of
    /// the sequence, and with none, `environment` is the one around it.
    /// O(those names).
    fn names_copied(
        &mut self,
        environment: Environment,
        given: u32,
        slots: u32,
    ) -> Result<(Environment, Frame), Wrong> {
        let before = match given {
            0 => None,
            _ => Some(environment.frame.ok_or(Wrong::malformed())?),
        };
        let outside = before.map_or(environment, |before| self.region.frames[before.0].parent);
        let frame = self.region.frame(outside, slots as usize);
        for name in 0..given {
            let before = before.ok_or(Wrong::malformed())?;
            let bound = self
                .region
                .frame_value(before, name)
                .ok_or(Wrong::malformed())?;
            self.region.give_in_frame(frame, name, bound);
        }
        Ok((outside, frame))
    }

    /// A call of a label: the rest of its sequence, from the statement
    /// after it, with the label and its parameters bound to the call's
    /// arguments. The names bound before it are copied into a frame of
    /// their own, as for a sequence taken up again, since the label may
    /// be called on another path. O(those names) beside the statements
    /// that follow.
    fn label_called(
        &mut self,
        work: &TermBuilder<'s>,
        sequence: crate::value::Closure,
        cursor: u32,
        label: crate::value::Neutral,
        arguments: Arguments,
    ) -> Result<Control, Wrong> {
        let stopped = self.region.closures[sequence.0];
        let Some((statements, result)) = self.form(work, stopped.instance, stopped.term).sequence()
        else {
            return Err(Wrong::malformed());
        };
        let (_, next) = statements
            .read(statements.at(cursor))
            .ok_or(Wrong::malformed())?;
        // The environment of the names bound before the label is the
        // frame of the sequence with those names visible, or, with none,
        // the environment around the sequence.
        let given = self.names_before(work, stopped, cursor)?;
        let (outside, frame) = self.names_copied(stopped.environment, given, statements.slots())?;
        self.region
            .give_in_frame(frame, given, Value::Neutral(label));
        for position in 0..arguments.count {
            let argument = self
                .region
                .argument(arguments, position)
                .ok_or(Wrong::malformed())?;
            self.region
                .give_in_frame(frame, given + 1 + position, argument);
        }
        let closure = ClosureNode {
            environment: outside,
            ..stopped
        };
        self.sequence_from(
            work,
            (closure, statements, result),
            Some(frame),
            given + 1 + arguments.count,
            Some(next.word()),
            None,
        )
    }

    /// How many names the statements of a sequence bind before the
    /// statement at a cursor; none before the case of a `match`. O(those
    /// statements).
    pub fn names_before(
        &self,
        work: &TermBuilder<'s>,
        sequence: ClosureNode,
        cursor: u32,
    ) -> Result<u32, Wrong> {
        let form = self.form(work, sequence.instance, sequence.term);
        if form.case().is_some() {
            return Ok(0);
        }
        let (statements, _) = form.sequence().ok_or(Wrong::malformed())?;
        let cursor = statements.at(cursor);
        let mut names = 0;
        let mut at = statements.start();
        while at != cursor {
            let (statement, next) = statements.read(at).ok_or(Wrong::malformed())?;
            names += statement.slots();
            at = next;
        }
        Ok(names)
    }

    /// A branch of a block read at an instance.
    pub fn branch_form<'a>(
        &self,
        work: &'a TermBuilder<'s>,
        instance: Instance,
        branch: luminus_terms::Branch,
    ) -> BranchForm<'a>
    where
        's: 'a,
    {
        match self.block(instance) {
            None => work.branch_form(branch),
            Some(block) => block.branch_form(branch),
        }
    }

    /// The body of a branch of a case on a value written with a
    /// constructor, at its fields.
    fn under_fields(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        form: luminus_terms::BranchForm<'_>,
        environment: Environment,
        fields: Arguments,
    ) -> Result<ClosureNode, Wrong> {
        let count = (form.names.len() - form.hypotheses.len()) as u32;
        let fields = fields.first(count).ok_or(Wrong::malformed())?;
        Ok(ClosureNode {
            instance,
            term: form.body,
            environment: self.under_names(work, instance, environment, fields, form)?,
        })
    }

    /// A type written out as a known former applied, as a literal
    /// states its type: the former as a value at its arguments, and the
    /// terms of the arguments. `Malformed` for any other term.
    fn written_known(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        type_: Term,
        environment: Environment,
        known: Known,
    ) -> Result<(crate::value::Rigid, Vec<Term>), Wrong> {
        let Some((function, arguments)) = self.form(work, instance, type_).application() else {
            return Err(Wrong::malformed());
        };
        let Some((target, site)) = self.form(work, instance, function.term()).mention() else {
            return Err(Wrong::malformed());
        };
        let global = self.resolve(work, instance, target);
        if self.known(work, global) != Some(known) {
            return Err(Wrong::malformed());
        }
        let terms: Vec<Term> = arguments.iter().collect();
        let parameters = self.region.reserve(terms.len());
        for (position, argument) in terms.iter().enumerate() {
            let value = self.argument(work, instance, *argument, environment)?;
            self.region.give(parameters, position as u32, value);
        }
        let mention = self.mention_of(work, instance, target, site)?;
        let of = Rigid(self.region.rigids.push(RigidNode {
            mention,
            arguments: Some(parameters),
        }));
        Ok((of, terms))
    }

    /// The value of an array where code runs (`Primitive::Array`, the
    /// closure of its term): the list of `.Initialized` of each item, seen
    /// as the array as `Primitive::Sized` is, so that it is written back at its type.
    /// One item repeated is one literal of the list, taken as many times
    /// as the count of its type says: the number a rule that compares
    /// computed (`Copies::Closed`, `spine.rs`), and the count as it stands
    /// otherwise, which the machine does not force (in a copy a key is its
    /// value). One that is no closed number gives a value nothing opens,
    /// the term kept, which a rule that compares takes up again
    /// (`operands.rs`, `repeated_step`): to the literal where the count
    /// computes to a number, and to the call of `replicate` the block
    /// states it read where it stays open (`Copies::Open`), which is the
    /// list an array that repeats its item where nothing runs is.
    pub fn array_at(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
        copies: Copies,
    ) -> Result<Value, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let (type_, cells, written): (Term, Term, Result<Vec<Term>, Term>) =
            match self.form(work, instance, term) {
                Form::Primitive {
                    type_,
                    primitive: Primitive::Array { cells_type, items },
                } => (type_, cells_type, Ok(items.iter().collect())),
                Form::Primitive {
                    type_,
                    primitive: Primitive::RepeatedArray { cells_type, item },
                } => (type_, cells_type, Err(item)),
                Form::Variable(_)
                | Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return Err(Wrong::malformed()),
            };
        let (of, content) = self.written_known(work, instance, cells, environment, Known::List)?;
        let [content] = content[..] else {
            return Err(Wrong::malformed());
        };
        let (content, held) =
            self.written_known(work, instance, content, environment, Known::Content)?;
        let [held] = held[..] else {
            return Err(Wrong::malformed());
        };
        let held = self.argument(work, instance, held, environment)?;
        let initialized = self
            .constructor_mention(
                work,
                self.region.rigids[content.0].mention,
                crate::enumerations::ContentForm::Initialized.number(),
            )
            .ok_or(Wrong::malformed())?;
        // The cell of an item: `.Initialized` of its value.
        let cell = |state: &mut Self, item: Term| -> Result<Value, Wrong> {
            let value = state.argument(work, instance, item, environment)?;
            let fields = state.run_of(&[held, value]);
            state.member_at(work, RigidNode::new(initialized, Some(fields)))
        };
        let item = match written {
            Ok(items) => {
                let given = self.region.reserve(items.len());
                for (position, item) in items.iter().enumerate() {
                    let cell = cell(self, *item)?;
                    self.region.give(given, position as u32, cell);
                }
                let items = ListItems::Each(given);
                let list = self.region.literal(LiteralNode::List { of, items });
                return self.array_seen(work, (instance, type_, environment), list);
            }
            Err(item) => item,
        };
        let count = match copies {
            Copies::Closed(count) => Repeated::Closed(count),
            Copies::Open { count, replicate } => Repeated::Open { count, replicate },
            Copies::AsItStands => {
                let count = self
                    .repeated_count(work, closure)?
                    .ok_or(Wrong::malformed())?;
                let layer = self.layer(work, count);
                if layer.of.is_none() || layer.rest.is_some() {
                    let closure = self.region.closure(closure);
                    return Ok(self.region.neutral(Head::Unopened(closure), None, None));
                }
                Repeated::Closed(layer.closed)
            }
        };
        let cell = cell(self, item)?;
        let list = match count {
            Repeated::Open { count, replicate } => {
                // The call of a definition, which no step of the machine
                // opens here: a neutral, as evaluation makes one.
                let arguments = self.run_of(&[Value::Rigid(content), count, cell]);
                self.eliminated(replicate, Elimination::Apply(arguments))?
            }
            Repeated::Closed(magnitude) if magnitude.is_empty() => {
                self.region.literal(LiteralNode::List {
                    of,
                    items: ListItems::Each(Arguments::NONE),
                })
            }
            Repeated::Closed(magnitude) => {
                let count = self.magnitude(&magnitude)?;
                let items = ListItems::Repeated { item: cell, count };
                self.region.literal(LiteralNode::List { of, items })
            }
        };
        self.array_seen(work, (instance, type_, environment), list)
    }

    /// A list of cells seen as the array of its type, written at
    /// `type_`, so that it is written back at its type.
    fn array_seen(
        &mut self,
        work: &TermBuilder<'s>,
        (instance, type_, environment): (Instance, Term, Environment),
        list: Value,
    ) -> Result<Value, Wrong> {
        let type_ = self.argument(work, instance, type_, environment)?;
        Ok(self.region.cast(crate::value::CastNode {
            from: type_,
            to: type_,
            value: list,
            proof: None,
            seen: Some(crate::value::Seen::Array),
        }))
    }

    /// The count of an array that repeats one item, the second argument of
    /// its type, as it stands: a binding is read through, and nothing is
    /// forced. None for an array of items each written.
    pub fn repeated_count(
        &mut self,
        work: &TermBuilder<'s>,
        closure: ClosureNode,
    ) -> Result<Option<Value>, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let Some((type_, Primitive::RepeatedArray { .. })) =
            self.form(work, instance, term).primitive()
        else {
            return Ok(None);
        };
        let Some((_, arguments)) = self.form(work, instance, type_).application() else {
            return Err(Wrong::malformed());
        };
        let Some(count) = arguments.iter().nth(1) else {
            return Err(Wrong::malformed());
        };
        let mut count = self.argument(work, instance, count, environment)?;
        while let Some(local) = count.as_it_stands().local()
            && let Some(value) = self.opened_local(local)
        {
            count = value;
        }
        Ok(Some(count))
    }

    /// The value of a term that stands as an argument.
    pub fn argument(
        &mut self,
        work: &TermBuilder<'s>,
        instance: Instance,
        term: Term,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        match self.form(work, instance, term) {
            Form::Application { .. }
            | Form::Projection { .. }
            | Form::Primitive {
                primitive:
                    Primitive::FieldAddress { .. }
                    | Primitive::View { .. }
                    | Primitive::Cut { .. }
                    | Primitive::CutThrough { .. }
                    | Primitive::Mend { .. }
                    | Primitive::MendThrough { .. }
                    | Primitive::Viewed { .. },
                ..
            }
            | Form::Cast { .. }
            | Form::Ap { .. }
            | Form::Sequence { .. }
            | Form::Match(..) => {
                let closure = ClosureNode {
                    instance,
                    term,
                    environment,
                };
                Ok(Value::Suspended(self.suspension(closure)))
            }
            // A list of cells seen as an array is its node at once: a
            // suspension forced towards a weak head would keep the list
            // the node opens to, which is of another type.
            // A tuple and a list hold their parts as arguments, a number
            // more than a value its rest, and an unknown its solution: each
            // comes back here for what it holds, so one written inside
            // another nests, as the term does. Every argument evaluated
            // goes through the guard, which costs a comparison where the
            // stack has room.
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Primitive { .. }
            | Form::Decided { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => {
                self.nested(|state| state.evaluate(work, instance, term, environment))
            }
        }
    }

    #[inline]
    pub fn mention(
        &mut self,
        work: &TermBuilder<'s>,
        at: Instance,
        target: Target,
        site: Option<Site>,
    ) -> Result<Value, Wrong> {
        let mention = self.mention_of(work, at, target, site)?;
        self.member(work, mention)
    }

    /// The one value of a member as a mention reads it, wherever the
    /// mention is written or a rule mentions it: a neutral for a
    /// definition, whose body is then opened once and held once, and a
    /// rigid for any other member, which every answer kept of it serves.
    /// O(1) expected.
    pub fn member(&mut self, work: &TermBuilder<'s>, mention: Mention) -> Result<Value, Wrong> {
        // Whether it unfolds is read at each mention: a member of the
        // block in work declared ahead is a definition, or no member
        // that unfolds, only from where it is written.
        let unfolds = match self
            .declaration(work, mention.global())
            .ok_or(Wrong::Undeclared)?
            .giving()
        {
            luminus_terms::Giving::Body => true,
            luminus_terms::Giving::External
            | luminus_terms::Giving::StaticCell
            | luminus_terms::Giving::Data => false,
        };
        if !unfolds {
            let key = mention.key();
            let shared = self.takes(Shortcut::Mentions);
            if shared
                && let Some(value) = self.region.mentions.get(key)
                && value.as_it_stands().application(&self.region).is_some()
            {
                return Ok(value);
            }
            let value = self.member_at(work, RigidNode::new(mention, None))?;
            if shared {
                // Over a neutral kept before the member was written.
                self.region.mentions.insert_since(key, value, usize::MAX);
            }
            return Ok(value);
        }
        let key = mention.key();
        let shared = self.takes(Shortcut::Mentions);
        if shared
            && let Some(value) = self.region.mentions.get(key)
            && value.as_it_stands().neutral().is_some()
        {
            return Ok(value);
        }
        let value = self.region.neutral(Head::Definition(mention), None, None);
        if shared {
            // Over a rigid kept before the member was written.
            self.region.mentions.insert_since(key, value, usize::MAX);
        }
        Ok(value)
    }

    /// The value of a member at its arguments, or alone: a constructor at
    /// a run of its arguments, or one of no binder alone, is that
    /// constructor applied (`ConstructedNode`), its parameters apart from
    /// its fields; any other member, and a constructor that takes binders
    /// alone, as a function is, is a member applied (`RigidNode`). Every
    /// value a member heads is made here or by `constructed`, so no
    /// constructor applied is a rigid value. O(1).
    ///
    /// # Errors
    ///
    /// `Malformed` for a constructor whose declaration cannot be read, and
    /// for one at a run that is not its parameters and its fields.
    pub fn member_at(&mut self, work: &TermBuilder<'s>, member: RigidNode) -> Result<Value, Wrong> {
        let Some(shape) = self.constructor_shape(work, member.mention)? else {
            return Ok(self.region.rigid(member));
        };
        let arguments = match member.arguments {
            Some(arguments) => arguments,
            // A constructor that takes binders is a function alone.
            None if shape.parameters > 0 || shape.fields > 0 => {
                return Ok(self.region.rigid(member));
            }
            None => Arguments::NONE,
        };
        let node = crate::value::ConstructedNode::new(member.mention, shape, arguments);
        Ok(self.region.constructed(node.ok_or(Wrong::malformed())?))
    }

    /// What the declaration of a member says its applications hold, where
    /// it is a constructor; none for any other member. Its type is read as
    /// written, since the machine opens nothing here: a function type of
    /// every binder, or its former, alone or at its indices, for one of no
    /// binder. The rule of a constructor refuses one this does not read
    /// (`luminus_typing`, `declarations.rs`, `constructor`). O(1).
    ///
    /// # Errors
    ///
    /// `Malformed` where its former is no `type`, its type has fewer
    /// binders than its former has parameters, or its type is written
    /// otherwise, as through a definition.
    pub fn constructor_shape(
        &mut self,
        work: &TermBuilder<'s>,
        mention: Mention,
    ) -> Result<Option<ConstructorShape>, Wrong> {
        let global = mention.global();
        let Some((type_, _, number, _)) = self
            .declaration(work, global)
            .and_then(Declaration::constructor)
        else {
            return Ok(None);
        };
        let former = self.former_of(work, global).ok_or(Wrong::malformed())?;
        let parameters = self.parameters(work, former)?;
        let reading = mention.reading();
        // The binders, and the member a type of no binder is headed by.
        let (binders, head) = match self.form(work, reading, type_) {
            Form::FunctionType { binders, .. } => (binders.len(), None),
            Form::Mention(target, _) => (0, Some(target)),
            Form::Application { function, .. } => {
                match self.form(work, reading, function.term()).mention() {
                    Some((target, _)) => (0, Some(target)),
                    None => return Err(Wrong::malformed()),
                }
            }
            Form::Variable(_)
            | Form::Sort(..)
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => return Err(Wrong::malformed()),
        };
        if let Some(target) = head {
            let named = self.resolve(work, reading, target);
            if !self.same_global(named, former) {
                return Err(Wrong::malformed());
            }
        }
        let fields = u32::try_from(binders)
            .ok()
            .and_then(|binders| binders.checked_sub(parameters))
            .ok_or(Wrong::malformed())?;
        Ok(Some(ConstructorShape {
            number,
            parameters,
            fields,
        }))
    }

    /// The one value of a member that never unfolds as a mention reads
    /// it, a former, a constructor or a member with no body, for a rule
    /// that knows the member is one (`member`). O(1) expected.
    pub fn rigid_member(&mut self, mention: Mention) -> Rigid {
        let key = mention.key();
        let shared = self.takes(Shortcut::Mentions);
        if shared && let Some(Value::Rigid(rigid)) = self.region.mentions.get(key) {
            return rigid;
        }
        let rigid = Rigid(self.region.rigids.push(RigidNode {
            mention,
            arguments: None,
        }));
        if shared {
            // Over a neutral kept before the member was written.
            self.region
                .mentions
                .insert_since(key, Value::Rigid(rigid), usize::MAX);
        }
        rigid
    }

    /// The neutral that eliminates a value whose head does not reduce.
    pub fn eliminated(&mut self, value: Value, elimination: Elimination) -> Result<Value, Wrong> {
        let (head, of) = match value {
            Value::Local(local) => (Head::Local(local), None),
            Value::Unknown(flexible) => (Head::Unknown(flexible), None),
            Value::Neutral(neutral) => (self.region.neutrals[neutral.0].head, Some(neutral)),
            // What a member with no body gives: the caller saw that it
            // is no constructor and no former.
            Value::Rigid(rigid) => (Head::Member(rigid), None),
            Value::Constructed(_)
            | Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => return Err(Wrong::malformed()),
        };
        Ok(self.region.neutral(head, of, Some(elimination)))
    }

    /// A function, forced, at its arguments.
    fn apply(
        &mut self,
        work: &TermBuilder<'s>,
        function: Value,
        arguments: Arguments,
    ) -> Result<Control, Wrong> {
        match function {
            Value::Function(closure) => {
                let closure = self.region.closures[closure.0];
                let (_, count, Some(body)) = self.shape(work, closure)? else {
                    return Err(Wrong::malformed());
                };
                if count != arguments.count as usize {
                    return Err(Wrong::malformed());
                }
                let frame = self.region.frame_over(closure.environment, arguments);
                Ok(Control::Enter(ClosureNode {
                    instance: closure.instance,
                    term: body,
                    environment: Environment::of(closure.environment, frame, arguments.count),
                }))
            }
            Value::Rigid(rigid) => {
                let node = self.region.rigids[rigid.0];
                if node.arguments.is_some() {
                    // What a declared function gave is called.
                    if !self.has_no_body(work, node.global()) {
                        return Err(Wrong::malformed());
                    }
                    let called = Elimination::Apply(arguments);
                    return Ok(Control::Return(self.eliminated(function, called)?));
                }
                // The number of an integer of a fixed type, and the bits
                // of a float, compute on a literal, so the call is a
                // neutral that may open.
                if matches!(
                    self.known(work, node.global()),
                    Some(Known::NumberOf { .. })
                ) {
                    let called = Elimination::Apply(arguments);
                    return Ok(Control::Return(self.eliminated(function, called)?));
                }
                Ok(Control::Return(self.member_at(
                    work,
                    RigidNode {
                        arguments: Some(arguments),
                        ..node
                    },
                )?))
            }
            stuck @ (Value::Sort(..)
            | Value::FunctionType(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_)) => Ok(Control::Return(
                self.eliminated(stuck, Elimination::Apply(arguments))?,
            )),
        }
    }

    /// What a function comes to at its arguments.
    #[inline]
    pub fn applied(
        &mut self,
        work: &TermBuilder<'s>,
        function: Value,
        arguments: Arguments,
    ) -> Result<Value, Wrong> {
        self.eliminate_value(work, function, Elimination::Apply(arguments))
    }

    /// How many parameters a former has, as it states. O(1).
    #[inline]
    pub fn parameters(&self, work: &TermBuilder<'s>, former: Global) -> Result<u32, Wrong> {
        match self.declaration(work, former) {
            Some(Declaration::Former { parameters, .. }) => Ok(parameters),
            _ => Err(Wrong::malformed()),
        }
    }

    /// The field of that number of a value: the field itself where the
    /// value is a tuple or a constructor with its arguments, in O(1), and
    /// otherwise the neutral that waits on the value.
    #[inline]
    pub fn project(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
        field: u32,
    ) -> Result<Value, Wrong> {
        let value = self.force(work, value)?;
        self.field(work, value, field)
    }

    /// The field of that number of a value that is forced.
    fn field(&mut self, work: &TermBuilder<'s>, value: Value, field: u32) -> Result<Value, Wrong> {
        let fields = match value {
            Value::Tuple(tuple) => self.region.tuples[tuple.0].fields,
            Value::Constructed(constructed) => self.region.constructeds[constructed.0].fields(),
            // A field of what a declared function gives waits.
            Value::Rigid(handle) => {
                if !self.has_no_body(work, self.region.rigids[handle.0].global()) {
                    return Err(Wrong::malformed());
                }
                return self.eliminated(value, Elimination::Project(field));
            }
            stuck @ (Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_)) => return self.eliminated(stuck, Elimination::Project(field)),
        };
        self.region
            .argument(fields, field)
            .ok_or(Wrong::malformed())
    }

    /// Whether a member is declared with no body: a declared function or
    /// value, which nothing opens, and no constructor and no former.
    #[inline]
    pub fn has_no_body(&mut self, work: &TermBuilder<'s>, global: Global) -> bool {
        match self.declaration(work, global) {
            Some(Declaration::External { .. } | Declaration::Declared { .. }) => true,
            Some(
                Declaration::Definition { .. }
                | Declaration::StaticCell { .. }
                | Declaration::Former { .. }
                | Declaration::Constructor { .. },
            )
            | None => false,
        }
    }

    /// Which constructor a forced value is of, for whoever takes it
    /// apart, a `match`, a statement and whoever writes one back: its
    /// number and its fields. A number and
    /// a list are the constructor they stand for (`constructor_parts`).
    /// None where the value waits, as what a declared member gives does.
    /// O(1), and for a literal the values of its fields.
    ///
    /// # Errors
    ///
    /// `Malformed` for a member that is neither, as a former.
    pub fn taken(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
    ) -> Result<Option<(ConstructorNumber, Arguments)>, Wrong> {
        let rigid = match value {
            Value::Rigid(handle) => self.region.rigids[handle.0],
            Value::Constructed(constructed) => {
                let node = self.region.constructeds[constructed.0];
                return Ok(Some((node.number(), node.fields())));
            }
            Value::Literal(_) => return self.constructor_parts(value),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_) => return Ok(None),
        };
        // What a member with no body gives waits.
        if self.has_no_body(work, rigid.global()) {
            Ok(None)
        } else {
            Err(Wrong::malformed())
        }
    }

    /// The value of a constructor of the `type` a former is, at the
    /// parameters it is given and at values for the fields: what a case
    /// takes apart where it is of that constructor. O(the arguments).
    ///
    /// # Errors
    ///
    /// `Malformed` where the former is given fewer arguments than it has
    /// parameters.
    pub fn of_constructor(
        &mut self,
        work: &TermBuilder<'s>,
        former: RigidNode,
        constructor: Mention,
        fields: &[Value],
    ) -> Result<Value, Wrong> {
        let parameters = self.parameters(work, former.global())?;
        let given = former.given();
        let of_type = given.first(parameters).ok_or(Wrong::malformed())?;
        let mut values = Vec::with_capacity(parameters as usize + fields.len());
        for value in self.region.arguments(of_type) {
            values.push(value.ok_or(Wrong::malformed())?);
        }
        values.extend_from_slice(fields);
        let arguments = self.run_of(&values);
        self.member_at(work, RigidNode::new(constructor, Some(arguments)))
    }

    /// The value of a constructor a value is written with, with its
    /// number: a value of a constructor, and a number or a list as the
    /// constructor it stands for (`constructor_form`). None for any
    /// other value, a type among them. The value is given at the head
    /// its reader needs. O(1), and one value for a literal.
    pub fn constructor_of(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
    ) -> Result<Option<crate::value::ConstructedNode>, Wrong> {
        let formed = self.constructor_form(work, value)?;
        Ok(formed.as_it_stands().constructor_applied(&self.region))
    }

    /// The value with what is suspended computed and a solved unknown at
    /// its head replaced. No definition is opened. O(1) where each cell
    /// on the way is filled.
    pub fn force(&mut self, work: &TermBuilder<'s>, mut value: Value) -> Result<Value, Wrong> {
        loop {
            let kept = match value {
                Value::Suspended(suspended) => self.region.suspensions[suspended.0].forced,
                Value::Unknown(flexible) => {
                    let node = self.region.flexibles[flexible.0];
                    if node.solved.is_none() && work.solution(node.unknown).is_none() {
                        self.region.met(node.unknown);
                        return Ok(value);
                    }
                    node.solved
                }
                Value::Neutral(neutral)
                    if self.region.neutrals[neutral.0].head.unknown().is_some() =>
                {
                    self.region.neutrals[neutral.0].unfolded
                }
                Value::Sort(..)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::Rigid(_)
                | Value::Constructed(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Local(_)
                | Value::Neutral(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(value),
            };
            match kept {
                Some(kept) => value = kept,
                None => {
                    let forced =
                        self.machine(work, Some(Pending::Forcing), Control::Return(value))?;
                    return Ok(self.read(forced));
                }
            }
        }
    }

    /// A neutral with its head opened one step: the body of the definition
    /// or the solution of the unknown, under the neutral's eliminations.
    /// None where the head is a variable, an unsolved unknown or a
    /// definition whose body is not written yet. Computed once for each
    /// neutral.
    pub fn unfolded(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
    ) -> Result<Option<Value>, Wrong> {
        let kept = self.region.neutrals[neutral.0].unfolded;
        if kept.is_some() {
            return Ok(kept);
        }
        let opened = self.machine(work, None, Control::Unfold(neutral))?;
        Ok((opened != Value::Neutral(neutral)).then_some(opened))
    }

    /// A neutral with its head opened one step, for a comparison that
    /// tries each step as written (`luminus_conversion`, `opened.rs`). Where the
    /// cell holds the weak head, the step is made again: two calls that
    /// meet at one call are then one as written there, and neither is
    /// computed to its end a second time (Lean keeps the weak head of a
    /// term and makes each step of `lazy_delta_reduction` again). What
    /// the step gives has the same weak head, kept in its cell, so each
    /// step after it costs a step too.
    ///
    /// Time: one step of the head, each time it is asked.
    pub fn stepped(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
    ) -> Result<Option<Value>, Wrong> {
        let node = self.region.neutrals[neutral.0];
        let (true, Some(weak)) = (node.whole, node.unfolded) else {
            return self.unfolded(work, neutral);
        };
        // The cell is emptied for the step and given back: the weak
        // head is older than the run, so no collection moves it.
        self.region.neutrals[neutral.0].unfolded = None;
        let step = self.machine(work, None, Control::Unfold(neutral));
        self.region.give_weak_head(neutral, weak);
        let step = step?;
        if let Some(next) = step.as_it_stands().neutral()
            && next != neutral
            && self.region.neutrals[next.0].unfolded.is_none()
        {
            self.region.give_weak_head(next, weak);
        }
        Ok(Some(if step == Value::Neutral(neutral) {
            weak
        } else {
            step
        }))
    }

    /// One step of opening a neutral, the measures before `measure` of
    /// the call it is being asked already: the neutral it eliminates is
    /// opened first, in the loop of the machine, so a long spine nests
    /// nothing. What is read from `since` on says whether the step is
    /// kept.
    fn unfold(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
        measure: u32,
        computed: bool,
        since: Since,
    ) -> Result<Control, Wrong> {
        let node = self.region.neutrals[neutral.0];
        if let Some(unfolded) = node.unfolded {
            // A cell that a rule which compares filled, or that read a
            // variable a refinement defined, rests on the refinements
            // in force.
            let rests = node.compared || self.region.rests(node.head);
            if rests {
                self.region.read_refined(None);
            }
            return Ok(Control::Return(unfolded));
        }
        // A call of a function the rules compute: its operands are
        // opened first, each on the stack of the machine.
        // A function computed with no definition has no other way.
        if computed
            && let Some(call) = self.computed_call(work, neutral)
            && (self.takes(Shortcut::Computing) || !call.is_definition())
        {
            let opened = self.operand_slots(&call);
            self.pending.push(Pending::Operand {
                neutral,
                opened,
                position: OperandPlace::FIRST,
                since,
            });
            self.pending.push(self.opening());
            return Ok(Control::Return(
                self.operand(&call, Self::opened_at(&call, 0))?,
            ));
        }
        // A call of a definition that unfolds only on closed arguments
        // opens here where they are closed as they stand; otherwise a rule
        // that compares, which computes them, opens it (`luminus_conversion`,
        // `held.rs`, `held_step`).
        if let (Some(of), Some(arguments)) =
            (node.of, node.elimination.and_then(Elimination::arguments))
            && let crate::value::NeutralNode {
                head,
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && let Some(mention) = head.definition()
            && self.only_when_closed(work, mention.global())
            && !self.closed_as_they_stand(arguments)?
        {
            return Ok(Control::Kept(neutral));
        }
        if let (Some(of), Some(arguments)) =
            (node.of, node.elimination.and_then(Elimination::arguments))
            && let crate::value::NeutralNode {
                head,
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && let Some((sequence, cursor)) = head.join()
            && let (_, _, Ends::Rest(_)) =
                self.join_statement(work, self.region.closures[sequence.0], cursor)?
        {
            // What the label's rest gives is the value of the call itself:
            // nothing of the call is left to run on it.
            self.pending.push(Pending::Unfolded { neutral, since });
            return self.label_called(work, sequence, cursor, of, arguments);
        }
        if let (Some(of), Some(arguments)) =
            (node.of, node.elimination.and_then(Elimination::arguments))
            && let crate::value::NeutralNode {
                head,
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && (head.definition().is_some() || head.join().is_some())
            && let Some((argument, next)) = self.measured(work, head, arguments, measure)?
        {
            self.pending.push(Pending::Piece {
                neutral,
                measure: next,
            });
            self.pending.push(self.opening());
            return Ok(Control::Return(argument));
        }
        Ok(match (node.of, node.head) {
            (Some(of), _) => {
                self.pending.push(Pending::Opened { neutral, since });
                Control::Unfold(of)
            }
            (None, Head::Local(local)) => match self.opened_local(local) {
                Some(opened) => self.opened(neutral, opened, since),
                None => Control::Kept(neutral),
            },
            (None, Head::Unknown(flexible)) => {
                self.pending.push(Pending::Opened { neutral, since });
                match self.solving(work, flexible) {
                    Some(control) => control,
                    None => {
                        self.pending.pop();
                        Control::Kept(neutral)
                    }
                }
            }
            // A cast computes by rules that compare (`cast.rs`), which
            // keep what they find in this cell.
            (None, Head::Unopened(_)) => Control::Kept(neutral),
            (None, Head::Cast(_) | Head::Ap(_) | Head::Decided(_) | Head::Member(_)) => {
                Control::Kept(neutral)
            }
            // A join point is its function under its own name, which is
            // this head: an `unbounded` one never opens.
            (None, Head::Join(sequence, cursor)) => {
                let node = self.region.closures[sequence.0];
                match self.join_statement(work, node, cursor)? {
                    (_, value, Ends::Order(_)) => {
                        let frame = self.region.frame(node.environment, 1);
                        self.region.give_in_frame(frame, 0, Value::Neutral(neutral));
                        self.pending.push(Pending::Opened { neutral, since });
                        Control::Enter(ClosureNode {
                            instance: node.instance,
                            term: value,
                            environment: Environment::of(node.environment, frame, 1),
                        })
                    }
                    // A label opens where it is called (`label_called`).
                    (_, _, Ends::Unbounded | Ends::Rest(_)) => Control::Kept(neutral),
                }
            }
            // A call of an action never reduces.
            (None, Head::Definition(mention)) if self.is_action(work, mention.global()) => {
                Control::Kept(neutral)
            }
            // A function the checker runs opens by a rule that compares,
            // which runs it with the checker's memory to a value form
            // (`constant.rs`, `checked_call`).
            (None, Head::Definition(mention)) if self.runs_in_checker(work, mention) => {
                Control::Kept(neutral)
            }
            // Nor does a definition that may not end.
            (None, Head::Definition(mention)) if self.not_ending(work, mention.global()) => {
                Control::Kept(neutral)
            }
            // Nor does a lemma: what uses it depends on its type alone.
            (None, Head::Definition(mention)) if self.gives_proof(work, mention.global()) => {
                Control::Kept(neutral)
            }
            // Nor does a definition of the block in work whose cycle of
            // calls is not whole: it is not known to end yet.
            (None, Head::Definition(mention))
                if self.block_of(mention.global()).is_none() && {
                    self.region.read_position();
                    !self.whole(work, mention.global().member)
                } =>
            {
                Control::Kept(neutral)
            }
            (None, Head::Definition(mention)) => match self.declaration(work, mention.global()) {
                Some(Declaration::Definition { body, .. }) => {
                    self.pending.push(Pending::Opened { neutral, since });
                    Control::Enter(ClosureNode {
                        instance: mention.reading(),
                        term: body,
                        environment: Environment::EMPTY,
                    })
                }
                Some(Declaration::Declared { .. }) => Control::Kept(neutral),
                _ => return Err(Wrong::malformed()),
            },
        })
    }

    /// What a reading that began at `start` read that may change, the
    /// unknowns asked of `run` (`Region::reads_since`).
    #[inline]
    pub fn reads_since(
        &self,
        work: &TermBuilder<'s>,
        start: ReadingStart,
    ) -> Option<crate::answers::Reads> {
        self.region
            .reads_since(start, |unknown| work.solution(unknown).is_none())
    }

    /// Whether a neutral waits on its head alone: a variable with no
    /// value or an unknown not solved, under calls and projections only
    /// (`NeutralNode::plain`). No rule opens such a spine: evaluation
    /// opens a neutral only through its head, and each step of a rule
    /// that compares reads a cast, a definition, a declared member or a
    /// move at the head, or a `match` on the way (`spine.rs`). Every
    /// level holds the head, so what the spine waits on is read in O(1),
    /// and nothing is kept for it.
    // tidy(decides plain): a spine of calls and projections on a variable opens by no rule
    pub fn waits_on_its_head(&self, work: &TermBuilder<'s>, neutral: Neutral) -> bool {
        let node = &self.region.neutrals[neutral.0];
        node.plain
            && match node.head {
                Head::Local(local) => self.region.locals[local.0].value.is_none(),
                Head::Unknown(flexible) => work
                    .solution(self.region.flexibles[flexible.0].unknown)
                    .is_none(),
                Head::Definition(_)
                | Head::Cast(_)
                | Head::Ap(_)
                | Head::Decided(_)
                | Head::Member(_)
                | Head::Unopened(_)
                | Head::Join(..) => false,
            }
    }

    /// Whether a neutral is kept as waiting, while what was read when it
    /// was found to still holds: by evaluation, or, where `compared`, by
    /// every rule that compares too (`Region::stuck`). What it rested on
    /// is read again. A neutral whose head is an unknown hangs on it.
    pub fn waits(&mut self, work: &TermBuilder<'s>, neutral: Neutral, compared: bool) -> bool {
        if !self.takes(Shortcut::Stuck) {
            return false;
        }
        let kept = self
            .region
            .stuck
            .get(neutral, |unknown| work.solution(unknown).is_none());
        match kept {
            Some(kept) if kept.answer || !compared => {
                self.region.answer(kept);
                true
            }
            _ => false,
        }
    }

    /// Keeps that a neutral waits, with what was read since `start`, and
    /// the unknown at its head where one is: by evaluation, or, where
    /// `compared`, by every rule that compares too. One kept as waiting by
    /// every rule stays so.
    pub fn keep_waiting(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
        start: ReadingStart,
        compared: bool,
    ) {
        let unsolved = |unknown| work.solution(unknown).is_none();
        if !compared
            && self
                .region
                .stuck
                .get(neutral, unsolved)
                .is_some_and(|kept| kept.answer)
        {
            return;
        }
        let mut reads = self.reads_since(work, start);
        if let (Some(reads), Some(flexible)) =
            (&mut reads, self.region.neutrals[neutral.0].head.unknown())
        {
            reads.wait_on(self.region.flexibles[flexible.0].unknown);
        }
        self.region.stuck.keep(neutral, compared, reads);
    }

    /// A neutral opened towards its weak head, for `Opening`. A neutral
    /// that eliminates an elimination waits on the stack while what it
    /// eliminates is opened to its weak head, and its own elimination
    /// then runs once. One step at a time would run every level of a
    /// spine again at each step of the head under them: the square of
    /// the steps, for a function that calls itself and reads the
    /// answer. Any other neutral is opened one step.
    ///
    /// The cell of the neutral is left alone. It holds one step, which
    /// reads no variable, and what a rule of computation reads on the
    /// way is found through it (`rules_of_computation.rs`). What is found here
    /// may read a variable a branch defined, so it is kept as an answer
    /// (`Region::through`).
    fn towards_weak_head(&mut self, work: &TermBuilder<'s>, neutral: Neutral) -> Control {
        let node = self.region.neutrals[neutral.0];
        let spine = node
            .of
            .filter(|of| node.unfolded.is_none() && self.region.neutrals[of.0].of.is_some());
        let Some(of) = spine else {
            return Control::Unfold(neutral);
        };
        if self.waits_on_its_head(work, neutral) {
            return Control::Kept(neutral);
        }
        if self.takes(Shortcut::Through)
            && let Some(kept) = self
                .region
                .through
                .get(neutral, |unknown| work.solution(unknown).is_none())
        {
            return Control::Return(self.region.answer(kept));
        }
        // A spine found to wait is told so again while nothing it read
        // changed: without it, each level of a spine that waits is
        // walked to its head each time it is asked, and a comparison
        // asks at each level.
        if self.waits(work, neutral, false) {
            return Control::Kept(neutral);
        }
        let start = self.region.reading_starts();
        self.pending.push(Pending::Weak { neutral, start });
        self.pending.push(self.opening());
        Control::Return(Value::Neutral(of))
    }

    /// What a neutral eliminates is opened to a value: the neutral's own
    /// elimination runs on it, and what that gives is kept as the
    /// neutral opened.
    fn opened(&mut self, neutral: Neutral, value: Value, since: Since) -> Control {
        match self.region.neutrals[neutral.0].elimination {
            None => {
                self.region.keep_step(neutral, value, since);
            }
            Some(elimination) => {
                self.pending.push(Pending::Unfolded { neutral, since });
                self.pending.push(Pending::Eliminate(elimination));
            }
        }
        Control::Return(value)
    }

    /// Whether a call of a definition, its head and its arguments, waits
    /// on an unknown by its list: an argument at a place of the list
    /// waits on one where it stands, so whether the call unfolds is not
    /// known yet (`Pending::Piece`). A rule that compares opens such a
    /// call one step against a value of another head (`luminus_conversion`,
    /// `held.rs`, `held_call`). Time: the weak head of each argument of the list, to
    /// the first that waits on an unknown.
    pub fn waits_by_its_list(
        &mut self,
        work: &TermBuilder<'s>,
        head: Neutral,
        arguments: Arguments,
    ) -> Result<bool, Wrong> {
        let head = self.region.neutrals[head.0].head;
        let mut measure = 0;
        while let Some((argument, next)) = self.measured(work, head, arguments, measure)? {
            let opened = self.weak_head(work, argument)?;
            if self.region.piece_of(opened).is_some() {
                return Ok(false);
            }
            if self.flexible(opened).is_some() {
                return Ok(true);
            }
            measure = next;
        }
        Ok(false)
    }

    /// The next argument of a call of a definition, from a measure on,
    /// that stands at a parameter its list names, with the measure after
    /// it. A call does not unfold where such an argument is a projection
    /// or an application of a variable that waits (`language/syntax.md`,
    /// Termination): the call goes down by it without taking a
    /// constructor apart, so opening it would open the next call, and
    /// the one after, with no end. Nor does it unfold where such an
    /// argument waits on an unknown, which may be solved to such a piece:
    /// it waits on the unknown, so a value does not follow when its
    /// unknowns were solved (`waits_by_its_list`). O(the measures passed
    /// over).
    fn measured(
        &self,
        work: &TermBuilder<'s>,
        head: Head,
        arguments: Arguments,
        measure: u32,
    ) -> Result<Option<(Value, u32)>, Wrong> {
        let next = |positions: &mut dyn Iterator<Item = Option<u32>>| {
            for (index, position) in positions.enumerate().skip(measure as usize) {
                if let Some(position) = position
                    && let Some(argument) = self.region.argument(arguments, position)
                {
                    return Some((argument, index as u32 + 1));
                }
            }
            None
        };
        Ok(match head {
            Head::Definition(mention) => {
                let global = mention.global();
                let termination = match self.block_of(global) {
                    None => work.termination(global.member),
                    Some(block) => block.termination(global.member),
                };
                termination.and_then(|termination| {
                    next(&mut termination.order.iter().map(|measure| match *measure {
                        luminus_terms::Measure::Parameter(position) => Some(position),
                        luminus_terms::Measure::Rank(_) => None,
                    }))
                })
            }
            Head::Join(sequence, cursor) => {
                let node = self.region.closures[sequence.0];
                match self.join_statement(work, node, cursor)? {
                    (_, _, Ends::Order(order)) => next(&mut order.iter().map(|&at| Some(at))),
                    // A label is never called in its body: a call of it
                    // always opens.
                    (_, _, Ends::Unbounded | Ends::Rest(_)) => None,
                }
            }
            Head::Local(_)
            | Head::Unknown(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Member(_)
            | Head::Unopened(_) => None,
        })
    }

    /// The type, the function and how it ends of the join point a
    /// sequence binds at a cursor. O(1).
    pub fn join_statement<'a>(
        &'a self,
        work: &'a TermBuilder<'s>,
        sequence: ClosureNode,
        cursor: u32,
    ) -> Result<(Term, Term, Ends<'a>), Wrong>
    where
        's: 'a,
    {
        let Some((statements, _)) = self.form(work, sequence.instance, sequence.term).sequence()
        else {
            return Err(Wrong::malformed());
        };
        match statements.read(statements.at(cursor)) {
            Some((
                SequenceStatement::Join {
                    type_, value, ends, ..
                },
                _,
            )) => Ok((type_, value, ends)),
            _ => Err(Wrong::malformed()),
        }
    }

    /// What an elimination comes to on a value.
    #[inline]
    pub fn eliminate_value(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
        elimination: Elimination,
    ) -> Result<Value, Wrong> {
        let waiting = Pending::Eliminate(elimination);
        let value = self.machine(work, Some(waiting), Control::Return(value))?;
        Ok(self.read(value))
    }

    /// The value with definitions and bindings opened until its head is
    /// none.
    #[inline]
    pub fn weak_head(&mut self, work: &TermBuilder<'s>, value: Value) -> Result<Value, Wrong> {
        let opening = self.opening();
        let value = self.machine(work, Some(opening), Control::Return(value))?;
        Ok(self.read(value))
    }

    /// A value a rule reads the head of, given back: where that head is
    /// an unsolved unknown, the unknown is noted for whoever reads it
    /// (`Region::met`). The one place a read notes one, but for `force`
    /// of an unknown itself. Evaluating a term to an unknown reads
    /// nothing of it, and notes nothing.
    fn read(&mut self, value: Value) -> Value {
        if let Some(unknown) = self.flexible(value) {
            self.region.met(unknown);
        }
        value
    }

    /// An opening that begins here.
    fn opening(&self) -> Pending {
        Pending::Opening {
            first: None,
            since: self.region.since(),
        }
    }

    /// The unknown at the head of a forced value, if one is.
    #[inline]
    pub fn flexible(&self, value: Value) -> Option<Unknown> {
        match value {
            Value::Unknown(flexible) => Some(self.region.flexibles[flexible.0].unknown),
            Value::Neutral(neutral) => self.region.neutrals[neutral.0]
                .head
                .unknown()
                .map(|flexible| self.region.flexibles[flexible.0].unknown),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }
}

impl<'s> crate::evaluate::State<'s> {
    /// The mention a term writes: the member its target names in the
    /// block of `at`, read under the mention at `site`. O(1) amortized,
    /// and for a site that is a path one lookup for each level of it.
    ///
    /// # Errors
    ///
    /// `Malformed` where the site names another block.
    pub fn mention_of(
        &mut self,
        work: &TermBuilder<'s>,
        at: Instance,
        target: luminus_terms::Target,
        site: Option<Site>,
    ) -> Result<Mention, crate::limits::Wrong> {
        let global = self.resolve(work, at, target);
        let reading = self.instance_of(work, global, at, site)?;
        Ok(Mention { global, reading })
    }

    /// A member mentioned by a rule, at no site: read where the block in
    /// work reads its block with no level raised (`unsited`).
    ///
    /// # Errors
    ///
    /// `Malformed` where the reading found is of another block.
    #[inline]
    pub fn by_rule(&mut self, global: Global) -> Result<Mention, crate::limits::Wrong> {
        let root = self.root;
        self.unsited(global, root)
    }

    /// A member mentioned by a rule at no site under the reading `at`:
    /// that reading for a member of its block, and the reading of the
    /// member's block under `at` with no site otherwise. The reading is
    /// found from the member's own block. O(1) amortized.
    ///
    /// # Errors
    ///
    /// `Malformed` where the reading found is of another block.
    pub fn unsited(
        &mut self,
        global: Global,
        at: Instance,
    ) -> Result<Mention, crate::limits::Wrong> {
        let reading = if self.same_block(global.source, self.region.instances[at.0].source) {
            at
        } else {
            self.instance_under(at, None, global.source)?
        };
        Ok(Mention { global, reading })
    }

    /// The constructors of the former a mention names, each read where
    /// the former is. O(the constructors).
    // tidy(decides global): the constructors a former's declaration names, at its reading
    pub fn constructor_mentions(&self, work: &TermBuilder<'s>, former: Mention) -> Vec<Mention> {
        let sibling = |member: &Member| Mention {
            global: Global {
                source: former.global.source,
                member: *member,
            },
            reading: former.reading,
        };
        match self.block_of(former.global) {
            None => work
                .constructors(former.global.member)
                .iter()
                .map(sibling)
                .collect(),
            Some(block) => block
                .constructors(former.global.member)
                .iter()
                .map(sibling)
                .collect(),
        }
    }

    /// The constructor of that number of the former a mention names,
    /// read where the former is. O(1).
    // tidy(decides global): the constructor a former's declaration names, at its reading
    pub fn constructor_mention(
        &self,
        work: &TermBuilder<'s>,
        former: Mention,
        number: ConstructorNumber,
    ) -> Option<Mention> {
        let member = match self.block_of(former.global) {
            None => number
                .item(work.constructors(former.global.member))
                .copied(),
            Some(block) => number
                .item(block.constructors(former.global.member))
                .copied(),
        }?;
        Some(Mention {
            global: Global {
                source: former.global.source,
                member,
            },
            reading: former.reading,
        })
    }

    /// The former of the constructor a mention names, read where the
    /// constructor is; none for a member that is no constructor. O(1).
    // tidy(decides global): the former a constructor's declaration names, at its reading
    pub(crate) fn former_mention(
        &mut self,
        work: &TermBuilder<'s>,
        constructor: Mention,
    ) -> Option<Mention> {
        let (_, former, _, _) = self
            .declaration(work, constructor.global)
            .and_then(luminus_terms::Declaration::constructor)?;
        Some(Mention {
            global: Global {
                source: constructor.global.source,
                member: former,
            },
            reading: constructor.reading,
        })
    }
}
