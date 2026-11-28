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
//! no refinement and not the position, as a cell of a neutral is
//! (`Region::keep_forced`). One whose head is an unknown is that unknown,
//! read through its solution as any value given before it was solved.
//! O(1) expected for each term asked,
//! and a suspension and an entry for each term a rule asks in an
//! environment, which go with the check, with a rollback, or, for what a
//! run made, at a collection.
//!
//! One evaluator reads the terms of the block in work, a builder or a
//! frozen block, and those of every block it reaches: a closure names its
//! instance, and the instance its block.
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
//! serves the rule of a sequence (`typing.rs`), which gives each slot a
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

use luminus_terms::Unknown;
use std::fmt::Debug;

use luminus_terms::{
    Binder, Block, BranchForm, Declaration, Ends, Form, Kind, Kinded, Known, Primitive, Read,
    SequenceStatement, Site, Target, Term,
};

use std::sync::Arc;

use luminus_structures::{GrowingStack, deeper};

use crate::rules::collect::Visitor;
use crate::rules::run::{Collection, Limits, Part, Shortcuts, Wrong};
use crate::rules::typed::Work;
use crate::rules::value::{
    Arguments, Closure, ClosureNode, Elimination, Environment, Flexible, FlexibleNode, Frame,
    Global, Head, Instance, InstanceNode, LiteralNode, Mention, Neutral, ReadingStart, Region,
    Rigid, RigidNode, Since, Source, Suspended, SuspensionNode, Value,
};
use luminus_structures::Set;

struct SourceNode<'s> {
    /// None for the block in work.
    block: Option<&'s Arc<Block>>,
    /// For each slot of the block's imports read so far, what it names.
    resolved: Vec<Option<Global>>,
}

/// What `State::mark` keeps, to come back to.
pub(crate) struct StateMark<'s> {
    limits: Limits,
    pending: usize,
    computing: bool,
    checker: bool,
    shortcuts: Shortcuts,
    collection: Collection,
    alive: usize,
    dropped: usize,
    running: bool,
    at_last: bool,
    levels_aside: u32,
    rows_in_work: Vec<[Value; 2]>,
    rows_depth: u32,
    matches_in_work: Vec<[(Instance, Term); 2]>,
    _sources: std::marker::PhantomData<&'s ()>,
}

/// The state of one check, apart from who runs it.
pub(crate) struct State<'s> {
    pub(crate) region: Region,
    sources: Vec<SourceNode<'s>>,
    /// The reading of the block in work.
    pub(crate) root: Instance,
    /// The limits of the definition in work (`within`): its budgets,
    /// which only refuse, and the tuning.
    pub(crate) limits: Limits,
    /// The steps left of `limits.steps`.
    pub(crate) steps: u64,
    /// The steps taken since the check was made, whatever budget they
    /// were spent within: what a record of the block cost to make. Taken
    /// steps stay taken where the check goes back to a checkpoint.
    pub(crate) taken: u64,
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
    /// Whether the rules run what the checker computes, with its memory:
    /// there an allocation never fails (`equation.rs`, `allocated_call`).
    pub(crate) checker: bool,
    /// The shortcuts the rules take.
    pub(crate) shortcuts: Shortcuts,
    collection: Collection,
    /// How many young nodes the last collection of the run in work
    /// left.
    alive: usize,
    /// How many nodes the collections of the run in work dropped: with
    /// those it still holds, what the run made.
    dropped: usize,
    /// Whether a run of the machine is in work: a run that begins then
    /// is inside a turn of it, whatever its stack holds.
    running: bool,
    /// Whether two calls of one definition that wait are compared by their
    /// arguments (`Check::at_last_begins`).
    pub(crate) at_last: bool,
    /// The source of each block of types the rules write themselves, once
    /// it is read, by the address of the block.
    own_blocks: Vec<(*const Block, Source)>,
    /// How many comparisons that set levels aside are in work
    /// (`Check::levels_aside`).
    pub(crate) levels_aside: u32,
    /// The pairs of equalities of types whose rows a comparison is
    /// inside of, the outermost first (`convert.rs`, `compare_equalities`).
    pub(crate) rows_in_work: Vec<[Value; 2]>,
    /// How many rows of equalities a comparison is inside of.
    pub(crate) rows_depth: u32,
    /// The pairs of the terms of two `match`es, or of two sequences
    /// stopped at a statement that takes a value apart, whose branches a
    /// comparison is inside of (`convert.rs`, `arms_begin`).
    pub(crate) matches_in_work: Vec<[(Instance, Term); 2]>,
    /// Where the rules stand on the clock of the block in work.
    pub(crate) standing: Standing,
    /// What the rules read of other blocks, where the driver asked for
    /// it (`Check::keep_reads`).
    pub(crate) reads: Option<std::cell::RefCell<Reads<'s>>>,
}

/// What the rules read of the members of other blocks, each part once, in
/// the order it was first read. Every such read goes through
/// `State::read_of`, so whoever keeps a record of the block by what it read
/// keeps it from here (`Check::take_reads`). Only a driver that asks for
/// them keeps them: the kernel's own walk reads what the walk that wrote
/// the block read, or less. A read stays read when an
/// attempt is given up: what an answer kept rests on it. A part read
/// again, most of the reads, is noted again in O(1) by a bit of its
/// member under the source it was read through, which a source keeps for
/// the check since no source is taken back; a part first read under a
/// source is O(1) expected. Space: a byte for each member of a source up
/// to the last one read, and an entry for each part read.
#[derive(Default)]
pub(crate) struct Reads<'s> {
    /// For each source, by member, the parts noted, a bit each.
    noted: Vec<Vec<u8>>,
    seen: Set<(usize, luminus_terms::Member, Part)>,
    order: Vec<(&'s Arc<Block>, luminus_terms::Member, Part)>,
}

/// Where the rules stand on the clock of the block in work
/// (`luminus_terms`, `Written`): what a mention of a member of it reads
/// depends on it. Whoever drives the rules says it (`Check::stand_at`,
/// `Check::forming`): the kernel at the type or the body of each member
/// in turn, an elaborator after all it wrote, which is where a check
/// stands until told otherwise.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Standing {
    /// The position on the clock: a definition unfolds inside its block
    /// only after the position its cycle closed at.
    position: u32,
    /// How many members have their declared type checked: a mention
    /// reads only those.
    declared: u32,
    /// The `type` whose constructors are being written, which lacks some
    /// of them: its class is not final.
    forming: Option<luminus_terms::Member>,
}

impl Standing {
    const AFTER_ALL: Self = Self {
        position: u32::MAX,
        declared: u32::MAX,
        forming: None,
    };
}

/// What is known of the kind of a function type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kinding {
    Is(Kind),
    /// The least kind so far, of a function type that reads a `type` of
    /// the block that lacks constructors, and the unknown that stands
    /// for the kind.
    Least(Kind, Unknown),
    /// The unknown the kind waits on.
    Waits(Unknown),
}

/// An arm of a `match`: its motive, the branch a constructor takes, the
/// default branch, or the proof a `match` on a quotient holds that its
/// branch gives one value for related values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arm {
    Motive,
    Constructor(u32),
    Default,
    Respects,
}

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
    /// Eliminates the value: a call, a field, a `match` or a sequence
    /// that stopped.
    Eliminate(Elimination),
    /// The `match` of a closure, whose scrutinee the value is. Apart
    /// from `Eliminate` so that a `match` that reduces makes no closure
    /// in the region.
    Match(ClosureNode),
    /// A sequence, `given` of whose names have their values, at the
    /// statement of a cursor, whose value this is. `reads` says the
    /// statement takes the value apart.
    Statement {
        closure: ClosureNode,
        names: Frame,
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
    /// definition where its equations say nothing of them. `since` is
    /// where the first operand began to open.
    Operand {
        neutral: Neutral,
        opened: Arguments,
        position: u32,
        since: Since,
    },
    /// Gives the value forced.
    Forcing,
}

const _: () = assert!(size_of::<Pending>() <= 40);

/// How many copies of its item an array that repeats one holds, as
/// whoever asks for its value knows it (`State::array_at`).
pub(crate) enum Copies {
    /// The count as it stands, which the machine does not force.
    AsItStands,
    /// A closed number a rule that compares computed.
    Closed(Vec<u32>),
    /// A count that stays open, with the `replicate` the block states
    /// it read.
    Open { count: Value, replicate: Value },
}

/// What an array holds of its items: each written, or one repeated a
/// closed number of times or a count that stays open.
enum Repeated {
    Each,
    Closed(Vec<u32>),
    Open { count: Value, replicate: Value },
}

/// Whether evaluating a term makes a node: anything but a variable, a
/// mention and a sort, whose value is one wherever it is read.
fn makes_a_node(form: Form<'_, Unknown>) -> bool {
    !matches!(form, Form::Variable(_) | Form::Mention(..) | Form::Sort(..))
}

/// Whether a value is the weak head of whatever opens to it under every
/// refinement: no neutral, no variable and no unknown, which may go on
/// once a variable is defined or an unknown solved.
pub(crate) fn is_whole(value: Value) -> bool {
    !matches!(
        value,
        Value::Neutral(_) | Value::Local(_) | Value::Unknown(_) | Value::Suspended(_)
    )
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
            Self::Match(closure) => closure.each(visitor),
            Self::Statement {
                closure,
                names,
                slots,
                ..
            } => {
                closure.each(visitor);
                visitor.names(names, *slots);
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
            Self::Eliminate(_) | Self::Match(_) | Self::Opening { .. } | Self::Forcing => true,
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
    pub(crate) fn new(mut region: Region, limits: Limits) -> Self {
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
            limits,
            steps: limits.steps,
            taken: 0,
            stack: GrowingStack::new(limits.stack, limits.tuning.stacks),
            pending: Vec::new(),
            computing: true,
            checker: false,
            shortcuts: limits.tuning.shortcuts,
            collection: limits.tuning.collection,
            alive: 0,
            dropped: 0,
            running: false,
            at_last: false,
            own_blocks: Vec::new(),
            rows_in_work: Vec::new(),
            rows_depth: 0,
            matches_in_work: Vec::new(),
            levels_aside: 0,
            standing: Standing::AFTER_ALL,
            reads: None,
        }
    }

    /// Stands at a position of the clock of the block in work, with the
    /// first `declared` members declared.
    pub(crate) fn stand_at(&mut self, position: u32, declared: u32) {
        self.standing.position = position;
        self.standing.declared = declared;
    }

    /// Says which `type` of the block in work has its constructors being
    /// written, if one has.
    pub(crate) fn forming(
        &mut self,
        former: Option<luminus_terms::Member>,
    ) -> Option<luminus_terms::Member> {
        std::mem::replace(&mut self.standing.forming, former)
    }

    /// Whether the cycle of calls of a definition of the block in work
    /// is whole where the rules stand: the block states how it ends, at
    /// a position before this one (`termination.rs`). Only then does it
    /// unfold inside its block. O(1).
    pub(crate) fn whole(&self, root: &impl Read, member: luminus_terms::Member) -> bool {
        root.termination(member)
            .is_some_and(|termination| termination.closed < self.standing.position)
    }

    /// Whether a `type` of the block in work has every constructor it
    /// will have where the rules stand. O(1).
    pub(crate) fn former_whole(&self, member: luminus_terms::Member) -> bool {
        self.standing.forming != Some(member)
    }

    /// What a member of the block in work is where the rules stand: none
    /// before its type is declared, and a `type` declared ahead is its
    /// type alone before its statement, as where the block was written,
    /// so nothing is known yet of its class there. A definition declared
    /// ahead is told apart by whether its cycle is whole (`whole`). O(1).
    fn declared_here(
        &self,
        root: &impl Read,
        member: luminus_terms::Member,
    ) -> Option<Declaration> {
        let written = root.written(member)?;
        let standing = self.standing;
        if member.index() >= standing.declared as usize || written.declared > standing.position {
            return None;
        }
        Some(match root.declaration(member)? {
            Declaration::Former { type_, .. } if written.defined > standing.position => {
                Declaration::Declared { type_ }
            }
            declaration => declaration,
        })
    }

    /// The state to come back to (`Check::checkpoint`), apart from the
    /// region: what nests, by a copy. The steps spent since stay spent:
    /// an attempt given up was work done. The blocks read stay read: each
    /// is a source the answers kept by block are keyed by, which outlive
    /// a rollback, so a source is never numbered again for another. The stack the walks nest on is as deep again once the walk
    /// that took the mark returns to it, whatever ended what it called.
    pub(crate) fn mark(&self) -> StateMark<'s> {
        let Self {
            region: _,
            sources: _,
            root: _,
            limits,
            steps: _,
            taken: _,
            stack: _,
            pending,
            computing,
            checker,
            shortcuts,
            collection,
            alive,
            dropped,
            running,
            at_last,
            own_blocks: _,
            levels_aside,
            rows_in_work,
            rows_depth,
            matches_in_work,
            // The driver says where it stands, between its attempts.
            standing: _,
            // What was read stays read.
            reads: _,
        } = self;
        StateMark {
            limits: *limits,
            pending: pending.len(),
            computing: *computing,
            checker: *checker,
            shortcuts: *shortcuts,
            collection: *collection,
            alive: *alive,
            dropped: *dropped,
            running: *running,
            at_last: *at_last,
            levels_aside: *levels_aside,
            rows_in_work: rows_in_work.clone(),
            rows_depth: *rows_depth,
            matches_in_work: matches_in_work.clone(),
            _sources: std::marker::PhantomData,
        }
    }

    pub(crate) fn back(&mut self, mark: StateMark<'s>) {
        let StateMark {
            limits,
            pending,
            computing,
            checker,
            shortcuts,
            collection,
            alive,
            dropped,
            running,
            at_last,
            levels_aside,
            rows_in_work,
            rows_depth,
            matches_in_work,
            _sources: _,
        } = mark;
        self.limits = limits;
        self.pending.truncate(pending);
        self.computing = computing;
        self.checker = checker;
        self.shortcuts = shortcuts;
        self.collection = collection;
        self.alive = alive;
        self.dropped = dropped;
        self.running = running;
        self.at_last = at_last;
        self.levels_aside = levels_aside;
        self.rows_in_work = rows_in_work;
        self.rows_depth = rows_depth;
        self.matches_in_work = matches_in_work;
    }

    /// From here on, the check spends within `limits`: each budget
    /// whole again, as a definition begins (`language/errors.md`,
    /// Limits). The tuning stays that of the check.
    pub(crate) fn within(&mut self, limits: Limits) {
        self.limits = Limits {
            tuning: self.limits.tuning,
            ..limits
        };
        self.steps = limits.steps;
        self.stack.limit(limits.stack);
    }

    pub(crate) fn step(&mut self) -> Result<(), Wrong> {
        self.taken += 1;
        self.steps = self
            .steps
            .checked_sub(1)
            .ok_or(Wrong::Bound(crate::Budget::Steps))?;
        Ok(())
    }

    /// One level of a walk that nests, on a stack that grows: refused
    /// where the stack may grow no more.
    pub(crate) fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        deeper(self, |state| &mut state.stack, inside)
            .unwrap_or_else(|| Err(Wrong::Bound(crate::Budget::Stack).into()))
    }

    pub(crate) fn block(&self, instance: Instance) -> Option<&'s Block> {
        self.sources[self.region.instances[instance.0].source.0 as usize]
            .block
            .map(|block| &**block)
    }

    /// The value of a binding, for a rule that reads it. None for a
    /// variable.
    pub(crate) fn opened_local(&mut self, local: crate::rules::value::Local) -> Option<Value> {
        let node = &mut self.region.locals[local.0];
        if node.refined {
            self.region.read_refined(Some(local));
        }
        self.region.locals[local.0].value
    }

    /// Whether a definition is stated or known to be an action: one that
    /// is not decided yet is read as none.
    pub(crate) fn is_action(&self, work: &Work<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => {
                self.region.read_position();
                work.acts(global.member)
                    .is_some_and(luminus_terms::Acts::is_action)
            }
            Some(block) => {
                self.read_of(block, global, Part::Acts);
                block
                    .acts(global.member)
                    .is_some_and(luminus_terms::Acts::is_action)
            }
        }
    }

    /// Whether a definition is a function the checker runs: its body is
    /// a function of that kind, which the function states whatever way
    /// its declared type is written. O(1), and nothing is evaluated.
    pub(crate) fn runs_in_checker(
        &self,
        work: &Work<'s>,
        mention: crate::rules::value::Mention,
    ) -> bool {
        let Some(Declaration::Definition { body, .. }) =
            self.declaration(work, mention.global(), Part::Body)
        else {
            return false;
        };
        matches!(
            self.form(work, mention.reading(), body),
            Form::Function {
                kind: luminus_terms::Kinded::Is(luminus_terms::Kind::Checked),
                ..
            }
        )
    }

    /// Whether a member is stated to give a proof at any arguments. O(1).
    pub(crate) fn gives_proof(&self, work: &Work<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => work.gives_proof(global.member),
            Some(block) => {
                self.read_of(block, global, Part::Kind);
                block.gives_proof(global.member)
            }
        }
    }

    /// Whether a definition is stated to unfold only on closed arguments
    /// (`language/theory.md`, Conversion and equality). O(1).
    pub(crate) fn only_when_closed(&self, work: &Work<'s>, global: Global) -> bool {
        match self.sources[global.source.0 as usize].block {
            None => work.only_when_closed(global.member),
            Some(block) => {
                self.read_of(block, global, Part::Kind);
                block.only_when_closed(global.member)
            }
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
        use crate::rules::value::Elimination;
        let mut stack = Vec::new();
        let mut seen: Set<Value> = Set::default();
        let environment = |region: &crate::rules::value::Region,
                           stack: &mut Vec<Value>,
                           mut at: Environment|
         -> Result<(), Wrong> {
            while let Some(frame) = at.frame {
                let node = region.frames[frame.0];
                for position in 0..at.visible {
                    stack.push(
                        region
                            .value(node.start + position)
                            .ok_or(Wrong::Malformed)?,
                    );
                }
                at = node.parent;
            }
            Ok(())
        };
        let push = |region: &crate::rules::value::Region,
                    stack: &mut Vec<Value>,
                    given: Arguments|
         -> Result<(), Wrong> {
            for position in 0..given.count {
                stack.push(
                    region
                        .value(given.start + position)
                        .ok_or(Wrong::Malformed)?,
                );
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
                            Some(Elimination::Match(closure) | Elimination::Take(closure, _)) => {
                                let environment_of = self.region.closures[closure.0].environment;
                                environment(&self.region, &mut stack, environment_of)?;
                            }
                            Some(Elimination::Address(..) | Elimination::View(..)) => {
                                return Ok(false);
                            }
                        }
                        if node.of.is_none() {
                            match node.head {
                                Head::Definition(_) | Head::Member(_) => {}
                                Head::Local(local) => stack.push(Value::Local(local)),
                                _ => return Ok(false),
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
    pub(crate) fn reading_of(&mut self, block: &'s Arc<Block>) -> Result<Instance, Wrong> {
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
    pub(crate) fn block_at(&self, source: Source) -> Option<&'s Arc<Block>> {
        self.sources[source.0 as usize].block
    }

    /// The block of a member; none for the block in work.
    pub(crate) fn block_of(&self, global: Global) -> Option<&'s Arc<Block>> {
        self.sources[global.source.0 as usize].block
    }

    /// The mention an instance is read under; none for the block in work.
    pub(crate) fn under(&self, instance: Instance) -> Option<(Instance, Option<Site>)> {
        self.region.instances[instance.0].under
    }

    pub(crate) fn form<'a>(
        &self,
        work: &'a Work<'s>,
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

    /// The branch a `match` takes for the constructor of a number: its
    /// own, or the default one.
    pub(crate) fn branch<'a>(
        &self,
        work: &'a Work<'s>,
        closure: ClosureNode,
        arm: Arm,
    ) -> Result<BranchForm<'a>, Wrong>
    where
        's: 'a,
    {
        let Form::Match {
            motive,
            branches,
            default,
            respects,
            ..
        } = self.form(work, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let branch = match arm {
            Arm::Motive => Some(motive),
            Arm::Constructor(number) => branches.get(number).or(default),
            Arm::Default => default,
            Arm::Respects => respects,
        };
        Ok(self.branch_form(work, closure.instance, branch.ok_or(Wrong::Malformed)?))
    }

    /// The kind of a function or of a function type, how many binders it
    /// has, and its body or its result. A tuple type has its fields for
    /// binders and nothing under them.
    pub(crate) fn shape(
        &self,
        work: &Work<'s>,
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
            _ => Err(Wrong::Malformed),
        }
    }

    pub(crate) fn binder(
        &self,
        work: &Work<'s>,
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
            _ => Err(Wrong::Malformed),
        }
    }

    /// The text of a name of the block a closure reads.
    pub(crate) fn text<'a>(
        &self,
        work: &'a Work<'s>,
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

    /// The branches of the `match` of a closure: the number of the
    /// constructor of each and how many fields it binds, its hypotheses
    /// aside, in the order of the numbers, and whether there is a default
    /// one. The proof a `match` on a quotient holds is no branch of
    /// these: no value reads it.
    pub(crate) fn match_branches(
        &self,
        work: &Work<'s>,
        closure: ClosureNode,
    ) -> Result<(Vec<(u32, usize)>, bool), Wrong> {
        let Form::Match {
            branches, default, ..
        } = self.form(work, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let written = branches
            .iter()
            .map(|(number, branch)| {
                let form = self.branch_form(work, closure.instance, branch);
                (number, form.names.len() - form.hypotheses.len())
            })
            .collect();
        Ok((written, default.is_some()))
    }

    /// The arms of a statement that takes a value apart, at a cursor of
    /// the sequence of a closure: the constructor it is for, those its
    /// other branches are for, and whether it has a default branch.
    /// O(the branches).
    pub(crate) fn take_arms(
        &self,
        work: &Work<'s>,
        closure: ClosureNode,
        cursor: u32,
    ) -> Result<(u32, Vec<u32>, bool), Wrong> {
        let Form::Sequence { statements, .. } = self.form(work, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        match statements.read(statements.at(cursor)) {
            Some((
                SequenceStatement::Take {
                    constructor,
                    others,
                    default,
                    ..
                },
                _,
            )) => Ok((
                constructor,
                others.iter().map(|(number, _)| number).collect(),
                default.is_some(),
            )),
            _ => Err(Wrong::Malformed),
        }
    }

    /// The body of an arm of the `match` of a closure at values for the
    /// names it binds.
    pub(crate) fn enter_branch(
        &mut self,
        work: &Work<'s>,
        closure: ClosureNode,
        arm: Arm,
        values: &[Value],
    ) -> Result<Value, Wrong> {
        let body = self.branch_body(work, closure, arm, values)?;
        self.evaluate(work, body.instance, body.term, body.environment)
    }

    /// The body of an arm of the `match` of a closure, with the
    /// environment of values for the fields it binds and of new
    /// variables for its hypotheses, not evaluated.
    pub(crate) fn branch_body(
        &mut self,
        work: &Work<'s>,
        closure: ClosureNode,
        arm: Arm,
        values: &[Value],
    ) -> Result<ClosureNode, Wrong> {
        let form = self.branch(work, closure, arm)?;
        if form.names.len() - form.hypotheses.len() != values.len() {
            return Err(Wrong::Malformed);
        }
        let given = self.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.region.give(given.start + position as u32, *value);
        }
        let environment = self.under_names(
            work,
            closure.instance,
            closure.environment,
            given.start,
            form,
        )?;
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
    pub(crate) fn under_names(
        &mut self,
        work: &Work<'s>,
        instance: Instance,
        outside: Environment,
        fields: u32,
        form: luminus_terms::BranchForm<'_>,
    ) -> Result<Environment, Wrong> {
        let names = form.names.len() as u32;
        let count = names - form.hypotheses.len() as u32;
        if form.hypotheses.is_empty() {
            let frame = self.region.frame_over(outside, fields);
            return Ok(Environment::of(outside, frame, count));
        }
        let frame = self.region.frame(outside, names as usize);
        let start = self.region.frames[frame.0].start;
        for field in 0..count {
            let value = self.region.value(fields + field).ok_or(Wrong::Malformed)?;
            self.region.give(start + field, value);
        }
        self.hypotheses(work, instance, outside, frame, count, form.hypotheses)?;
        Ok(Environment::of(outside, frame, names))
    }

    /// Gives the values of a frame after its first `before` a new
    /// variable for each hypothesis, of the type stated for it under the
    /// values before it.
    pub(crate) fn hypotheses(
        &mut self,
        work: &Work<'s>,
        instance: Instance,
        outside: Environment,
        frame: crate::rules::value::Frame,
        before: u32,
        types: luminus_terms::Terms<'_>,
    ) -> Result<(), Wrong> {
        let start = self.region.frames[frame.0].start;
        for (position, type_) in types.iter().enumerate() {
            let at = before + position as u32;
            let inside = Environment::of(outside, frame, at);
            let type_ = self.argument(work, instance, type_, inside)?;
            let variable = self.region.local(type_);
            self.region.give(start + at, variable);
        }
        Ok(())
    }

    /// The value of a branch of the block in work at values for its
    /// fields, with new variables for its hypotheses.
    pub(crate) fn branch_at(
        &mut self,
        work: &Work<'s>,
        branch: luminus_terms::Branch,
        environment: Environment,
        fields: &[Value],
    ) -> Result<Value, Wrong> {
        let instance = self.root;
        let form = self.branch_form(work, instance, branch);
        if form.fields() != fields.len() {
            return Err(Wrong::Malformed);
        }
        let given = self.region.reserve(fields.len());
        for (position, value) in fields.iter().enumerate() {
            self.region.give(given.start + position as u32, *value);
        }
        let inside = self.under_names(work, instance, environment, given.start, form)?;
        self.evaluate(work, instance, form.body, inside)
    }

    /// The free range of the term of a closure.
    pub(crate) fn free_range(&self, work: &Work<'s>, closure: ClosureNode) -> u32 {
        match self.block(closure.instance) {
            None => work.free_range(closure.term),
            Some(block) => block.free_range(closure.term),
        }
    }

    /// Whether two closures read one term of one block.
    pub(crate) fn same_term(&self, left: ClosureNode, right: ClosureNode) -> bool {
        let source = |closure: ClosureNode| self.region.instances[closure.instance.0].source;
        left.term == right.term && self.same_block(source(left), source(right))
    }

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
    pub(crate) fn own(&self, global: Global) -> bool {
        self.sources[global.source.0 as usize].block.is_none()
    }

    pub(crate) fn same_global(&self, left: Global, right: Global) -> bool {
        left.member == right.member && self.same_block(left.source, right.source)
    }

    /// The member a mention names. O(1); the first reading of a slot of a
    /// block's imports adds the block it names to those of the check.
    pub(crate) fn resolve(
        &mut self,
        work: &Work<'s>,
        instance: Instance,
        target: Target,
    ) -> Global {
        let source = self.region.instances[instance.0].source;
        self.resolve_in(work, source, target)
    }

    /// The member a target of a block names, the block read as its
    /// source. O(1) once resolved.
    pub(crate) fn resolve_in(&mut self, work: &Work<'s>, source: Source, target: Target) -> Global {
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

    /// What a member is, read for one part of it. Every read of a member
    /// of another block goes through here and `constructors`, and is told
    /// to whoever runs the rules.
    pub(crate) fn declaration(
        &self,
        work: &Work<'s>,
        global: Global,
        part: Part,
    ) -> Option<Declaration> {
        match self.sources[global.source.0 as usize].block {
            None => {
                self.region.read_position();
                self.declared_here(work, global.member)
            }
            Some(block) => {
                self.read_of(block, global, part);
                block.declaration(global.member)
            }
        }
    }

    /// Notes that a rule read a part of a member of another block, the
    /// block of the source of `global`.
    pub(crate) fn read_of(&self, block: &'s Arc<Block>, global: Global, part: Part) {
        let Some(reads) = &self.reads else {
            return;
        };
        let mut reads = reads.borrow_mut();
        let (source, member) = (global.source.0 as usize, global.member);
        if reads.noted.len() <= source {
            reads.noted.resize_with(source + 1, Vec::new);
        }
        let noted = &mut reads.noted[source];
        if noted.len() <= member.index() {
            noted.resize(member.index() + 1, 0);
        }
        let bit = 1 << part as u8;
        if noted[member.index()] & bit != 0 {
            return;
        }
        noted[member.index()] |= bit;
        if reads
            .seen
            .insert((Arc::as_ptr(block) as usize, member, part))
        {
            reads.order.push((block, member, part));
        }
    }

    /// What the rules read of other blocks since the last time it was
    /// taken, in the order it was first read.
    pub(crate) fn take_reads(&mut self) -> Vec<(&'s Arc<Block>, luminus_terms::Member, Part)> {
        self.reads
            .as_mut()
            .map(|reads| std::mem::take(reads.get_mut()).order)
            .unwrap_or_default()
    }

    pub(crate) fn constructors(
        &self,
        work: &Work<'s>,
        former: Global,
    ) -> Vec<luminus_terms::Member> {
        match self.sources[former.source.0 as usize].block {
            None => work.constructors(former.member).to_vec(),
            Some(block) => {
                self.read_of(block, former, Part::Constructors);
                block.constructors(former.member).to_vec()
            }
        }
    }

    /// The constructors of a former, each a member of its block.
    /// O(the constructors).
    pub(crate) fn constructor_globals(&self, work: &Work<'s>, former: Global) -> Vec<Global> {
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
    pub(crate) fn former_of(&mut self, work: &Work<'s>, constructor: Global) -> Option<Global> {
        match self.declaration(work, constructor, Part::Kind)? {
            Declaration::Constructor { former, .. } => Some(Global {
                source: constructor.source,
                member: former,
            }),
            _ => None,
        }
    }

    pub(crate) fn height(&self, work: &Work<'s>, global: Global) -> u32 {
        match self.sources[global.source.0 as usize].block {
            None => work.height(global.member),
            Some(block) => {
                self.read_of(block, global, Part::Kind);
                block.height(global.member)
            }
        }
    }

    /// The declared type of a member as a mention reads it.
    pub(crate) fn declared_type(
        &mut self,
        work: &Work<'s>,
        mention: Mention,
    ) -> Result<Value, Wrong> {
        let declaration = self
            .declaration(work, mention.global(), Part::Type)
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
    pub(crate) fn type_by_rule(&mut self, work: &Work<'s>, global: Global) -> Result<Value, Wrong> {
        let mention = self.by_rule(global)?;
        self.declared_type(work, mention)
    }

    pub(crate) fn lookup(
        &self,
        mut environment: Environment,
        mut index: u32,
    ) -> Result<Value, Wrong> {
        loop {
            let frame = self.region.frames[environment.frame.ok_or(Wrong::Malformed)?.0];
            if index < environment.visible {
                let position = frame.start + environment.visible - 1 - index;
                return self.region.value(position).ok_or(Wrong::Malformed);
            }
            index -= environment.visible;
            environment = frame.parent;
        }
    }

    /// An environment with the value at `index` replaced: the frames from
    /// the innermost to the one that holds it are copied, and the frames
    /// outside it are shared. O(the values of the frames copied).
    pub(crate) fn replaced(
        &mut self,
        environment: Environment,
        index: u32,
        value: Value,
    ) -> Result<Environment, Wrong> {
        // The environments down to the one whose frame holds the index,
        // each with the position it replaces, if it is that one.
        let mut copied = Vec::new();
        let (mut at, mut index) = (environment, index);
        loop {
            let frame = self.region.frames[at.frame.ok_or(Wrong::Malformed)?.0];
            if index < at.visible {
                copied.push((at, Some(at.visible - 1 - index)));
                break;
            }
            copied.push((at, None));
            index -= at.visible;
            at = frame.parent;
        }
        let mut parent = self.region.frames[at.frame.ok_or(Wrong::Malformed)?.0].parent;
        for (environment, position) in copied.into_iter().rev() {
            let old = self.region.frames[environment.frame.ok_or(Wrong::Malformed)?.0].start;
            let frame = self.region.frame(parent, environment.visible as usize);
            let start = self.region.frames[frame.0].start;
            for offset in 0..environment.visible {
                let kept = match position {
                    Some(position) if position == offset => value,
                    _ => self.region.value(old + offset).ok_or(Wrong::Malformed)?,
                };
                self.region.give(start + offset, kept);
            }
            parent = Environment::of(parent, frame, environment.visible);
        }
        Ok(parent)
    }

    /// An environment without its `under` innermost values. O(1) for each
    /// frame it leaves. Where it takes every visible value of a frame the
    /// answer is the environment outside that frame, which is the same
    /// scope (`Environment::of`).
    pub(crate) fn outside(
        &self,
        mut environment: Environment,
        mut under: u32,
    ) -> Result<Environment, Wrong> {
        while under >= environment.visible && under > 0 {
            under -= environment.visible;
            environment = self.region.frames[environment.frame.ok_or(Wrong::Malformed)?.0].parent;
        }
        environment.visible -= under;
        Ok(environment)
    }

    pub(crate) fn evaluate(
        &mut self,
        work: &Work<'s>,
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
        if self.running || !self.shortcuts.values || !makes_a_node(self.form(work, instance, term))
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
    fn held_or_entered(&mut self, work: &Work<'s>, closure: ClosureNode) -> Control {
        if self.shortcuts.values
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
        work: &Work<'s>,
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
                && self.region.young_nodes() + self.dropped > self.collection.after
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
        const EVERY: u32 = 256;
        let over = turn.is_multiple_of(EVERY) && self.held() > self.limits.space;
        let due = self.collection.during == 0
            || (turn.is_multiple_of(EVERY)
                && self.region.young_nodes() >= self.collection.during.max(4 * self.alive));
        if over || due {
            self.collect(control);
        }
        if over && self.held() > self.limits.space {
            return Err(Wrong::Bound(crate::Budget::Space));
        }
        Ok(())
    }

    /// The loop of the machine. A neutral whose head does not open is
    /// its own answer.
    fn turns(
        &mut self,
        work: &Work<'s>,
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
                Control::Unfold(neutral) => self.unfold(work, neutral, 0, true)?,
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
                    let top = self.pending.pop().ok_or(Wrong::Malformed)?;
                    self.resume(work, top, value)?
                }
                Control::Kept(neutral) => {
                    if self.pending.len() == base {
                        return Ok(Value::Neutral(neutral));
                    }
                    match self.pending.pop().ok_or(Wrong::Malformed)? {
                        Pending::Opened { neutral: outer, .. } => Control::Kept(outer),
                        Pending::Opening { .. } => Control::Deliver(Value::Neutral(neutral)),
                        top => self.resume(work, top, Value::Neutral(neutral))?,
                    }
                }
            };
        }
    }

    /// One step of a term: its value, or what it waits for pushed and
    /// the term to go on with.
    fn enter(&mut self, work: &Work<'s>, closure: ClosureNode) -> Result<Control, Wrong> {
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
                    None => crate::rules::level::Found::LOWEST,
                },
            ),
            Form::FunctionType { .. } => Value::FunctionType(self.region.closure(closure)),
            Form::Function { .. } => Value::Function(self.region.closure(closure)),
            Form::TupleType { .. } => Value::TupleType(self.region.closure(closure)),
            Form::Tuple { fields } => {
                let given = self.region.reserve(fields.len());
                for (position, field) in fields.iter().enumerate() {
                    let value = self.argument(work, instance, field, environment)?;
                    self.region.give(given.start + position as u32, value);
                }
                self.region.tuple(given)
            }
            Form::Projection { value, field } => {
                self.pending
                    .push(Pending::Eliminate(Elimination::Project(field)));
                return Ok(self.held_or_entered(work, inside(value)));
            }
            Form::Primitive {
                primitive,
                type_,
                parts,
            } => match primitive {
                Primitive::FieldAddress { constructor, field } => {
                    let type_ = self.region.closure(inside(type_));
                    let at = crate::rules::cells::FieldAt { constructor, field };
                    self.pending
                        .push(Pending::Eliminate(Elimination::Address(type_, at)));
                    return Ok(Control::Enter(inside(parts.get(0))));
                }
                // The value in a cell read for its tag is the value.
                Primitive::Tag => return Ok(Control::Enter(inside(parts.get(1)))),
                // The view of an address keeps its type and its values.
                Primitive::View => {
                    let type_ = self.region.closure(inside(type_));
                    let values = parts.from(1);
                    let given = self.region.reserve(values.len());
                    for (position, value) in values.iter().enumerate() {
                        let value = self.argument(work, instance, value, environment)?;
                        self.region.give(given.start + position as u32, value);
                    }
                    self.pending
                        .push(Pending::Eliminate(Elimination::View(type_, given)));
                    return Ok(Control::Enter(inside(parts.get(0))));
                }
                Primitive::Array { .. } => self.array_at(work, closure, Copies::AsItStands)?,
                // A list of cells seen as an array is that list, where a
                // rule that compares opens it: a cast from the array type
                // to itself, which keeps how it was written.
                Primitive::Sized => {
                    let type_ = self.argument(work, instance, type_, environment)?;
                    let node = crate::rules::value::CastNode {
                        from: type_,
                        to: type_,
                        value: self.argument(work, instance, parts.get(0), environment)?,
                        proof: Some(self.argument(work, instance, parts.get(1), environment)?),
                        seen: Some(crate::rules::value::Seen::Sized(self.argument(
                            work,
                            instance,
                            parts.get(2),
                            environment,
                        )?)),
                    };
                    self.region.cast(node)
                }
                // A move of tokens nothing opens.
                Primitive::Cut { .. } | Primitive::Mend { .. } | Primitive::Viewed { .. } => {
                    let closure = self.region.closure(inside(term));
                    self.region.neutral(Head::Unopened(closure), None, None)
                }
            },
            Form::Sequence { statements, .. } => {
                let frame = self.region.frame(environment, statements.slots() as usize);
                return self.sequence_from(work, closure, frame, 0, None, None);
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
                let natural = match self.form(work, instance, type_) {
                    Form::Mention(target, site) => {
                        let global = self.resolve(work, instance, target);
                        (self.known(work, global) == Some(Known::Natural)).then_some((target, site))
                    }
                    _ => None,
                };
                match natural {
                    Some((target, site)) => {
                        let Value::Rigid(of) = self.mention(work, instance, target, site)? else {
                            return Err(Wrong::Malformed);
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
                let Form::Mention(target, site) = self.form(work, instance, type_) else {
                    return Err(Wrong::Malformed);
                };
                let global = self.resolve(work, instance, target);
                if self.known(work, global) != Some(Known::Natural) {
                    return Err(Wrong::Malformed);
                }
                let Value::Rigid(of) = self.mention(work, instance, target, site)? else {
                    return Err(Wrong::Malformed);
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
                    self.region.give(given.start + position as u32, value);
                }
                self.region.literal(LiteralNode::List {
                    of,
                    items: given,
                    repeated: None,
                })
            }
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                let node = crate::rules::value::CastNode {
                    from: self.argument(work, instance, from, environment)?,
                    to: self.argument(work, instance, to, environment)?,
                    value: self.argument(work, instance, value, environment)?,
                    proof: Some(self.argument(work, instance, proof, environment)?),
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
                let node = crate::rules::value::ApNode {
                    family: self.argument(work, instance, family, environment)?,
                    left: self.argument(work, instance, left, environment)?,
                    right: self.argument(work, instance, right, environment)?,
                    proof: self.argument(work, instance, proof, environment)?,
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
                    self.region.give(given.start + position as u32, value);
                }
                self.pending
                    .push(Pending::Eliminate(Elimination::Apply(given)));
                return Ok(self.held_or_entered(work, inside(function)));
            }
            Form::Match { scrutinee, .. } => {
                self.pending.push(Pending::Match(closure));
                return Ok(self.held_or_entered(work, inside(scrutinee)));
            }
        };
        Ok(Control::Return(value))
    }

    /// The list of a list of cells seen as an array, alone, with nothing
    /// that eliminates it; none for any other value.
    pub(crate) fn sized_cells(&self, value: Value) -> Option<Value> {
        let Value::Neutral(neutral) = value else {
            return None;
        };
        let node = self.region.neutrals[neutral.0];
        let (Head::Cast(cast), None, None) = (node.head, node.of, node.elimination) else {
            return None;
        };
        let cast = self.region.casts[cast.0];
        cast.seen.map(|_| cast.value)
    }

    /// One step of forcing a value that what waits on top reads: the
    /// value where nothing of it is suspended, or what computes it.
    fn forced(&mut self, work: &Work<'s>, value: Value) -> Result<Control, Wrong> {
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
            Value::Neutral(neutral)
                if matches!(self.region.neutrals[neutral.0].head, Head::Unknown(_)) =>
            {
                Control::Unfold(neutral)
            }
            _ => Control::Deliver(value),
        })
    }

    /// The value of the solution of an unknown in its environment, kept
    /// once computed; none while it is not solved.
    fn solving(&mut self, work: &Work<'s>, flexible: Flexible) -> Option<Control> {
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
        work: &Work<'s>,
        waiting: Pending,
        value: Value,
    ) -> Result<Control, Wrong> {
        // A list seen as an array is that list to whatever takes it
        // apart: nothing compares to open it.
        if matches!(
            waiting,
            Pending::Eliminate(_) | Pending::Match(_) | Pending::Statement { .. }
        ) && let Some(cells) = self.sized_cells(value)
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
            // The address of a field is the address it is of and a step:
            // nothing opens it.
            Pending::Eliminate(
                elimination @ (Elimination::Address(..) | Elimination::View(..)),
            ) => Control::Return(self.eliminated(value, elimination)?),
            Pending::Eliminate(Elimination::Match(made)) => {
                let closure = self.region.closures[made.0];
                self.scrutinize(work, value, closure, Some(made))?
            }
            Pending::Eliminate(Elimination::Take(stopped, cursor)) => {
                let stopped = self.region.closures[stopped.0];
                self.sequence_taken_up(work, stopped, cursor, value)?
            }
            Pending::Match(closure) => self.scrutinize(work, value, closure, None)?,
            Pending::Statement {
                closure,
                names,
                given,
                cursor,
                ..
            } => self.sequence_from(work, closure, names, given, Some(cursor), Some(value))?,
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
                if !self.region.keep_weak_head(neutral, value, start.since()) {
                    let reads = self.reads_since(work, start);
                    self.region.through.keep(neutral, value, reads);
                }
                Control::Return(value)
            }
            Pending::Unfolded { neutral, since } => {
                self.region.keep_step(neutral, value, since);
                Control::Return(value)
            }
            Pending::Opening { first, since } => match value {
                Value::Neutral(neutral) => {
                    self.step()?;
                    let first = first.or(Some(neutral));
                    self.pending.push(Pending::Opening { first, since });
                    self.towards_weak_head(work, neutral)
                }
                Value::Local(local) => match self.opened_local(local) {
                    Some(opened) => {
                        self.step()?;
                        self.pending.push(Pending::Opening { first, since });
                        Control::Return(opened)
                    }
                    None => Control::Deliver(value),
                },
                _ => {
                    if let Some(first) = first {
                        self.region.keep_weak_head(first, value, since);
                    }
                    Control::Deliver(value)
                }
            },
            Pending::Piece { neutral, measure } => {
                let waits = self.region.piece_of(value).is_some();
                match waits {
                    true => Control::Kept(neutral),
                    false => self.unfold(work, neutral, measure, false)?,
                }
            }
            Pending::Operand {
                neutral,
                opened,
                position,
                since,
            } => {
                let call = self.computed_call(work, neutral).ok_or(Wrong::Malformed)?;
                // A number more than a value is opened through the
                // value too, so an operand is one closed part over what
                // is no number, however it was written.
                if let Some(under) = self.operand_opened(work, opened.start + position, value)? {
                    self.pending.push(Pending::Operand {
                        neutral,
                        opened,
                        position,
                        since,
                    });
                    self.pending.push(self.opening());
                    return Ok(Control::Return(under));
                }
                if position + 1 < Self::operands_read(&call) {
                    self.pending.push(Pending::Operand {
                        neutral,
                        opened,
                        position: position + 1,
                        since,
                    });
                    self.pending.push(self.opening());
                    Control::Return(self.operand(&call, position + 1)?)
                } else {
                    match self.operate(work, &call, opened)? {
                        Some(computed) => {
                            self.step()?;
                            self.region.keep_step(neutral, computed, since);
                            Control::Return(computed)
                        }
                        None => self.unfold(work, neutral, 0, false)?,
                    }
                }
            }
            Pending::Forcing => Control::Deliver(value),
        })
    }

    /// A sequence from one of its statements on, the first where no
    /// cursor is given: each statement is evaluated into its names, and
    /// the result goes on. `closure` is the sequence in the environment
    /// around it, `frame` holds its names, of which `given` have their
    /// values, and `taken` is the value of the statement at `cursor`
    /// where it is known already, forced where the statement takes it
    /// apart. A statement whose value is not known waits for it on the
    /// machine's stack. A statement that takes apart a value which waits
    /// stops the sequence there, as a neutral.
    fn sequence_from(
        &mut self,
        work: &Work<'s>,
        closure: ClosureNode,
        frame: Frame,
        mut given: u32,
        cursor: Option<u32>,
        mut taken: Option<Value>,
    ) -> Result<Control, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let Form::Sequence { statements, result } = self.form(work, instance, term) else {
            return Err(Wrong::Malformed);
        };
        let slots = statements.slots();
        let start = self.region.frames[frame.0].start;
        let mut cursor = cursor.map_or(statements.start(), |word| statements.at(word));
        while let Some((statement, next)) = statements.read(cursor) {
            let inside = Environment::of(environment, frame, given);
            let written = match statement {
                SequenceStatement::Bind { value, .. }
                | SequenceStatement::Open { value, .. }
                | SequenceStatement::Take { value, .. } => value,
                // A join point is its head: nothing of it runs here. A
                // label's entry is the value of the sequence from here,
                // and a call of it goes on with the rest.
                SequenceStatement::Join { value, ends, .. } => {
                    let sequence = self.region.closure(ClosureNode {
                        instance,
                        term,
                        environment: inside,
                    });
                    let head = self
                        .region
                        .neutral(Head::Join(sequence, cursor.word()), None, None);
                    self.region.give(start + given, head);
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
                self.step()?;
                self.pending.push(Pending::Statement {
                    closure,
                    names: frame,
                    given,
                    cursor: cursor.word(),
                    slots,
                    reads: !matches!(statement, SequenceStatement::Bind { .. }),
                });
                return Ok(Control::Enter(ClosureNode {
                    instance,
                    term: written,
                    environment: inside,
                }));
            };
            match statement {
                SequenceStatement::Bind { .. } => {
                    self.region.give(start + given, value);
                    given += 1;
                }
                SequenceStatement::Join { .. } => return Err(Wrong::Malformed),
                SequenceStatement::Open { names, .. } => {
                    let fields = names.len() as u32;
                    for field in 0..fields {
                        let projected = self.field(work, value, field)?;
                        self.region.give(start + given + field, projected);
                    }
                    given += fields;
                }
                SequenceStatement::Take {
                    constructor,
                    names,
                    hypotheses,
                    others,
                    default,
                    ..
                } => {
                    let fields = (names.len() - hypotheses.len()) as u32;
                    let (number, arguments) = match self.taken(work, value)? {
                        Some(taken) => taken,
                        None => {
                            let stuck = value;
                            let stopped = self.region.closure(ClosureNode {
                                instance,
                                term,
                                environment: inside,
                            });
                            let taken = Elimination::Take(stopped, cursor.word());
                            return Ok(Control::Return(self.eliminated(stuck, taken)?));
                        }
                    };
                    if number != constructor {
                        let (_, branch) = other_arm(|number| others.get(number), default, number)
                            .ok_or(Wrong::Malformed)?;
                        let form = self.branch_form(work, instance, branch);
                        return Ok(Control::Enter(
                            self.under_fields(work, instance, form, inside, arguments)?,
                        ));
                    }
                    // The fields are the last arguments: the parameters
                    // of the type come before them.
                    let parameters = arguments
                        .count
                        .checked_sub(fields)
                        .ok_or(Wrong::Malformed)?;
                    for field in 0..fields {
                        let value = self.region.value(arguments.start + parameters + field);
                        self.region
                            .give(start + given + field, value.ok_or(Wrong::Malformed)?);
                    }
                    given += fields;
                    self.hypotheses(work, instance, environment, frame, given, hypotheses)?;
                    given += hypotheses.len() as u32;
                }
            }
            cursor = next;
        }
        if given != slots {
            return Err(Wrong::Malformed);
        }
        Ok(Control::Enter(ClosureNode {
            instance,
            term: result,
            environment: Environment::of(environment, frame, slots),
        }))
    }

    /// A sequence that stopped at a statement, taken up now that the
    /// value the statement takes apart is known: the names bound before
    /// the statement are copied into a frame of its own, since the frame
    /// they stand in may be taken up again at another value. O(those
    /// names) beside the statements that follow.
    fn sequence_taken_up(
        &mut self,
        work: &Work<'s>,
        stopped: ClosureNode,
        cursor: u32,
        value: Value,
    ) -> Result<Control, Wrong> {
        let Form::Sequence { statements, .. } = self.form(work, stopped.instance, stopped.term)
        else {
            return Err(Wrong::Malformed);
        };
        let given = self.names_before(work, stopped, cursor)?;
        // The environment of the names bound before is the frame of the
        // sequence with those names visible, or, with none, the
        // environment around the sequence.
        let (outside, before) = if given == 0 {
            (stopped.environment, 0)
        } else {
            let frame = stopped.environment.frame.ok_or(Wrong::Malformed)?;
            let node = self.region.frames[frame.0];
            (node.parent, node.start)
        };
        let frame = self.region.frame(outside, statements.slots() as usize);
        let start = self.region.frames[frame.0].start;
        for name in 0..given {
            let bound = self.region.value(before + name).ok_or(Wrong::Malformed)?;
            self.region.give(start + name, bound);
        }
        let closure = ClosureNode {
            environment: outside,
            ..stopped
        };
        self.sequence_from(work, closure, frame, given, Some(cursor), Some(value))
    }

    /// A call of a label: the rest of its sequence, from the statement
    /// after it, with the label and its parameters bound to the call's
    /// arguments. The names bound before it are copied into a frame of
    /// their own, as for a sequence taken up again, since the label may
    /// be called on another path. O(those names) beside the statements
    /// that follow.
    fn label_called(
        &mut self,
        work: &Work<'s>,
        sequence: crate::rules::value::Closure,
        cursor: u32,
        label: crate::rules::value::Neutral,
        arguments: Arguments,
    ) -> Result<Control, Wrong> {
        let stopped = self.region.closures[sequence.0];
        let Form::Sequence { statements, .. } = self.form(work, stopped.instance, stopped.term)
        else {
            return Err(Wrong::Malformed);
        };
        let (_, next) = statements
            .read(statements.at(cursor))
            .ok_or(Wrong::Malformed)?;
        // The environment of the names bound before the label is the
        // frame of the sequence with those names visible, or, with none,
        // the environment around the sequence.
        let given = self.names_before(work, stopped, cursor)?;
        let (outside, before) = if given == 0 {
            (stopped.environment, 0)
        } else {
            let frame = stopped.environment.frame.ok_or(Wrong::Malformed)?;
            let node = self.region.frames[frame.0];
            (node.parent, node.start)
        };
        let frame = self.region.frame(outside, statements.slots() as usize);
        let start = self.region.frames[frame.0].start;
        for name in 0..given {
            let bound = self.region.value(before + name).ok_or(Wrong::Malformed)?;
            self.region.give(start + name, bound);
        }
        self.region.give(start + given, Value::Neutral(label));
        for position in 0..arguments.count {
            let argument = self
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)?;
            self.region.give(start + given + 1 + position, argument);
        }
        let closure = ClosureNode {
            environment: outside,
            ..stopped
        };
        self.sequence_from(
            work,
            closure,
            frame,
            given + 1 + arguments.count,
            Some(next.word()),
            None,
        )
    }

    /// How many names the statements of a sequence bind before the
    /// statement at a cursor. O(those statements).
    pub(crate) fn names_before(
        &self,
        work: &Work<'s>,
        sequence: ClosureNode,
        cursor: u32,
    ) -> Result<u32, Wrong> {
        let Form::Sequence { statements, .. } = self.form(work, sequence.instance, sequence.term)
        else {
            return Err(Wrong::Malformed);
        };
        let cursor = statements.at(cursor);
        let mut names = 0;
        let mut at = statements.start();
        while at != cursor {
            let (statement, next) = statements.read(at).ok_or(Wrong::Malformed)?;
            names += statement.slots();
            at = next;
        }
        Ok(names)
    }

    /// A branch of a block read at an instance.
    pub(crate) fn branch_form<'a>(
        &self,
        work: &'a Work<'s>,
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

    /// The body of a branch on a value written with a constructor: its
    /// fields are the last arguments, the parameters of the type coming
    /// before them.
    fn under_fields(
        &mut self,
        work: &Work<'s>,
        instance: Instance,
        form: luminus_terms::BranchForm<'_>,
        environment: Environment,
        arguments: Arguments,
    ) -> Result<ClosureNode, Wrong> {
        let fields = (form.names.len() - form.hypotheses.len()) as u32;
        let parameters = arguments
            .count
            .checked_sub(fields)
            .ok_or(Wrong::Malformed)?;
        Ok(ClosureNode {
            instance,
            term: form.body,
            environment: self.under_names(
                work,
                instance,
                environment,
                arguments.start + parameters,
                form,
            )?,
        })
    }

    /// A type written out as a known former applied, as a literal
    /// states its type: the former as a value at its arguments, and the
    /// terms of the arguments. `Malformed` for any other term.
    fn written_known(
        &mut self,
        work: &Work<'s>,
        instance: Instance,
        type_: Term,
        environment: Environment,
        known: Known,
    ) -> Result<(crate::rules::value::Rigid, Vec<Term>), Wrong> {
        let Form::Application {
            function,
            arguments,
        } = self.form(work, instance, type_)
        else {
            return Err(Wrong::Malformed);
        };
        let Form::Mention(target, site) = self.form(work, instance, function) else {
            return Err(Wrong::Malformed);
        };
        let global = self.resolve(work, instance, target);
        if self.known(work, global) != Some(known) {
            return Err(Wrong::Malformed);
        }
        let terms: Vec<Term> = arguments.iter().collect();
        let parameters = self.region.reserve(terms.len());
        for (position, argument) in terms.iter().enumerate() {
            let value = self.argument(work, instance, *argument, environment)?;
            self.region.give(parameters.start + position as u32, value);
        }
        let mention = self.mention_of(work, instance, target, site)?;
        let Value::Rigid(of) = self.region.rigid(RigidNode {
            mention,
            arguments: Some(parameters),
        }) else {
            return Err(Wrong::Malformed);
        };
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
    /// (`convert.rs`, `repeated_step`): to the literal where the count
    /// computes to a number, and to the call of `replicate` the block
    /// states it read where it stays open (`Copies::Open`), which is the
    /// list an array that repeats its item where nothing runs is.
    pub(crate) fn array_at(
        &mut self,
        work: &Work<'s>,
        closure: ClosureNode,
        copies: Copies,
    ) -> Result<Value, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let Form::Primitive {
            primitive: Primitive::Array { repeated },
            type_,
            parts,
        } = self.form(work, instance, term)
        else {
            return Err(Wrong::Malformed);
        };
        let (cells, items) = (parts.get(0), parts.from(1));
        let (of, content) = self.written_known(work, instance, cells, environment, Known::List)?;
        let [content] = content[..] else {
            return Err(Wrong::Malformed);
        };
        let (content, held) =
            self.written_known(work, instance, content, environment, Known::Content)?;
        let [held] = held[..] else {
            return Err(Wrong::Malformed);
        };
        let held = self.argument(work, instance, held, environment)?;
        let initialized = self
            .constructor_mention(work, self.region.rigids[content.0].mention, 1)
            .ok_or(Wrong::Malformed)?;
        let items: Vec<Term> = items.iter().collect();
        let repeated = if repeated {
            if items.len() != 1 {
                return Err(Wrong::Malformed);
            }
            match copies {
                Copies::Closed(count) => Repeated::Closed(count),
                Copies::Open { count, replicate } => Repeated::Open { count, replicate },
                Copies::AsItStands => {
                    let count = self
                        .repeated_count(work, closure)?
                        .ok_or(Wrong::Malformed)?;
                    let layer = self.layer(work, count);
                    if layer.of.is_none() || layer.rest.is_some() {
                        let closure = self.region.closure(closure);
                        return Ok(self.region.neutral(Head::Unopened(closure), None, None));
                    }
                    Repeated::Closed(layer.closed)
                }
            }
        } else {
            Repeated::Each
        };
        let given = self.region.reserve(items.len());
        for (position, item) in items.iter().enumerate() {
            let value = self.argument(work, instance, *item, environment)?;
            let fields = self.region.reserve(2);
            self.region.give(fields.start, held);
            self.region.give(fields.start + 1, value);
            let cell = self.region.rigid(RigidNode {
                mention: initialized,
                arguments: Some(fields),
            });
            self.region.give(given.start + position as u32, cell);
        }
        let list = match repeated {
            Repeated::Open { count, replicate } => {
                // The call of a definition, which no step of the machine
                // opens here: a neutral, as evaluation makes one.
                let cell = self.region.value(given.start).ok_or(Wrong::Malformed)?;
                let arguments = self.run_of(&[Value::Rigid(content), count, cell]);
                self.eliminated(replicate, Elimination::Apply(arguments))?
            }
            Repeated::Closed(magnitude) if magnitude.is_empty() => {
                self.region.literal(LiteralNode::List {
                    of,
                    items: Arguments::NONE,
                    repeated: None,
                })
            }
            Repeated::Closed(magnitude) => {
                let repeated = Some(self.magnitude(&magnitude)?);
                self.region.literal(LiteralNode::List {
                    of,
                    items: given,
                    repeated,
                })
            }
            Repeated::Each => self.region.literal(LiteralNode::List {
                of,
                items: given,
                repeated: None,
            }),
        };
        let type_ = self.argument(work, instance, type_, environment)?;
        Ok(self.region.cast(crate::rules::value::CastNode {
            from: type_,
            to: type_,
            value: list,
            proof: None,
            seen: Some(crate::rules::value::Seen::Array),
        }))
    }

    /// The count of an array that repeats one item, the second argument of
    /// its type, as it stands: a binding is read through, and nothing is
    /// forced. None for an array of items each written.
    pub(crate) fn repeated_count(
        &mut self,
        work: &Work<'s>,
        closure: ClosureNode,
    ) -> Result<Option<Value>, Wrong> {
        let ClosureNode {
            instance,
            term,
            environment,
        } = closure;
        let Form::Primitive {
            primitive: Primitive::Array { repeated: true },
            type_,
            ..
        } = self.form(work, instance, term)
        else {
            return Ok(None);
        };
        let Form::Application { arguments, .. } = self.form(work, instance, type_) else {
            return Err(Wrong::Malformed);
        };
        let Some(count) = arguments.iter().nth(1) else {
            return Err(Wrong::Malformed);
        };
        let mut count = self.argument(work, instance, count, environment)?;
        while let Value::Local(local) = count
            && let Some(value) = self.opened_local(local)
        {
            count = value;
        }
        Ok(Some(count))
    }

    /// The value of a term that stands as an argument.
    pub(crate) fn argument(
        &mut self,
        work: &Work<'s>,
        instance: Instance,
        term: Term,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        match self.form(work, instance, term) {
            Form::Application { .. }
            | Form::Match { .. }
            | Form::Projection { .. }
            | Form::Primitive {
                primitive:
                    Primitive::FieldAddress { .. }
                    | Primitive::View
                    | Primitive::Cut { .. }
                    | Primitive::Mend { .. }
                    | Primitive::Viewed { .. },
                ..
            }
            | Form::Cast { .. }
            | Form::Ap { .. }
            | Form::Sequence { .. } => {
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
            _ => self.nested(|state| state.evaluate(work, instance, term, environment)),
        }
    }

    pub(crate) fn mention(
        &mut self,
        work: &Work<'s>,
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
    pub(crate) fn member(&mut self, work: &Work<'s>, mention: Mention) -> Result<Value, Wrong> {
        // Whether it unfolds is read at each mention: a member of the
        // block in work declared ahead is a definition, or no member
        // that unfolds, only from where it is written.
        let unfolds = matches!(
            self.declaration(work, mention.global(), Part::Kind)
                .ok_or(Wrong::Undeclared)?,
            Declaration::Definition { .. } | Declaration::Declared { .. }
        );
        if !unfolds {
            return Ok(Value::Rigid(self.rigid_member(mention)));
        }
        let key = mention.key();
        let shared = self.shortcuts.mentions;
        if shared && let Some(value @ Value::Neutral(_)) = self.region.mentions.get(key) {
            return Ok(value);
        }
        let value = self.region.neutral(Head::Definition(mention), None, None);
        if shared {
            // Over a rigid kept before the member was written.
            self.region.mentions.insert_since(key, value, usize::MAX);
        }
        Ok(value)
    }

    /// The one value of a member that never unfolds as a mention reads
    /// it, a former, a constructor or a member with no body, for a rule
    /// that knows the member is one (`member`). O(1) expected.
    pub(crate) fn rigid_member(&mut self, mention: Mention) -> Rigid {
        let key = mention.key();
        let shared = self.shortcuts.mentions;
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
    pub(crate) fn eliminated(
        &mut self,
        value: Value,
        elimination: Elimination,
    ) -> Result<Value, Wrong> {
        let (head, of) = match value {
            Value::Local(local) => (Head::Local(local), None),
            Value::Unknown(flexible) => (Head::Unknown(flexible), None),
            Value::Neutral(neutral) => (self.region.neutrals[neutral.0].head, Some(neutral)),
            // What a member with no body gives: the caller saw that it
            // is no constructor and no former.
            Value::Rigid(rigid) => (Head::Member(rigid), None),
            _ => return Err(Wrong::Malformed),
        };
        Ok(self.region.neutral(head, of, Some(elimination)))
    }

    /// A function, forced, at its arguments.
    fn apply(
        &mut self,
        work: &Work<'s>,
        function: Value,
        arguments: Arguments,
    ) -> Result<Control, Wrong> {
        match function {
            Value::Function(closure) => {
                let closure = self.region.closures[closure.0];
                let (_, count, Some(body)) = self.shape(work, closure)? else {
                    return Err(Wrong::Malformed);
                };
                if count != arguments.count as usize {
                    return Err(Wrong::Malformed);
                }
                let frame = self.region.frame_over(closure.environment, arguments.start);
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
                        return Err(Wrong::Malformed);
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
                Ok(Control::Return(self.region.rigid(RigidNode {
                    arguments: Some(arguments),
                    ..node
                })))
            }
            stuck => Ok(Control::Return(
                self.eliminated(stuck, Elimination::Apply(arguments))?,
            )),
        }
    }

    /// What a function comes to at its arguments.
    pub(crate) fn applied(
        &mut self,
        work: &Work<'s>,
        function: Value,
        arguments: Arguments,
    ) -> Result<Value, Wrong> {
        self.eliminate_value(work, function, Elimination::Apply(arguments))
    }

    /// How many parameters a former has, as it states. O(1).
    pub(crate) fn parameters(&self, work: &Work<'s>, former: Global) -> Result<u32, Wrong> {
        match self.declaration(work, former, Part::Kind) {
            Some(Declaration::Former { parameters, .. }) => Ok(parameters),
            _ => Err(Wrong::Malformed),
        }
    }

    /// The field of that number of a value: the field itself where the
    /// value is a tuple or a constructor with its arguments, in O(1), and
    /// otherwise the neutral that waits on the value.
    pub(crate) fn project(
        &mut self,
        work: &Work<'s>,
        value: Value,
        field: u32,
    ) -> Result<Value, Wrong> {
        let value = self.force(work, value)?;
        self.field(work, value, field)
    }

    /// The field of that number of a value that is forced.
    fn field(&mut self, work: &Work<'s>, value: Value, field: u32) -> Result<Value, Wrong> {
        let (fields, skipped) = match value {
            Value::Tuple(tuple) => (self.region.tuples[tuple.0].fields, 0),
            Value::Rigid(handle) => {
                let rigid = self.region.rigids[handle.0];
                let Some(former) = self.former_of(work, rigid.global()) else {
                    // A field of what a declared function gives waits.
                    if !self.has_no_body(work, rigid.global()) {
                        return Err(Wrong::Malformed);
                    }
                    return self.eliminated(value, Elimination::Project(field));
                };
                let parameters = self.parameters(work, former)?;
                (rigid.arguments.unwrap_or(Arguments::NONE), parameters)
            }
            stuck => return self.eliminated(stuck, Elimination::Project(field)),
        };
        let position = skipped.checked_add(field).ok_or(Wrong::Malformed)?;
        if position >= fields.count {
            return Err(Wrong::Malformed);
        }
        self.region
            .value(fields.start + position)
            .ok_or(Wrong::Malformed)
    }

    /// Whether a member is declared with no body: a declared function or
    /// value, which nothing opens, and no constructor and no former.
    pub(crate) fn has_no_body(&mut self, work: &Work<'s>, global: Global) -> bool {
        matches!(
            self.declaration(work, global, Part::Kind),
            Some(Declaration::External { .. } | Declaration::Declared { .. })
        )
    }

    /// Which constructor a forced value is of, for whoever takes it
    /// apart, a `match`, a statement and whoever writes one back: its
    /// number and its arguments, whose fields are the last. A number and
    /// a list are the constructor they stand for (`constructor_parts`).
    /// None where the value waits, as what a declared member gives does.
    /// O(1), and for a literal the values of its fields.
    ///
    /// # Errors
    ///
    /// `Malformed` for a member that is neither, as a former.
    pub(crate) fn taken(
        &mut self,
        work: &Work<'s>,
        value: Value,
    ) -> Result<Option<(u32, Arguments)>, Wrong> {
        let Value::Rigid(handle) = value else {
            return self.constructor_parts(value);
        };
        let rigid = self.region.rigids[handle.0];
        match self.declaration(work, rigid.global(), Part::Kind) {
            Some(Declaration::Constructor { number, .. }) => {
                Ok(Some((number, rigid.arguments.unwrap_or(Arguments::NONE))))
            }
            _ if self.has_no_body(work, rigid.global()) => Ok(None),
            _ => Err(Wrong::Malformed),
        }
    }

    /// The value of a constructor a value is written with, with its
    /// number: a value of a constructor, and a number or a list as the
    /// constructor it stands for (`constructor_form`). None for any
    /// other value, a type among them. The value is given at the head
    /// its reader needs. O(1), and one value for a literal.
    pub(crate) fn constructor_of(
        &mut self,
        work: &Work<'s>,
        value: Value,
    ) -> Result<Option<(RigidNode, u32)>, Wrong> {
        let Value::Rigid(handle) = self.constructor_form(work, value)? else {
            return Ok(None);
        };
        let rigid = self.region.rigids[handle.0];
        Ok(match self.declaration(work, rigid.global(), Part::Kind) {
            Some(Declaration::Constructor { number, .. }) => Some((rigid, number)),
            _ => None,
        })
    }

    /// The `match` of a closure on the value of its scrutinee, forced.
    /// `made` is the closure in the region, where it is there already.
    fn scrutinize(
        &mut self,
        work: &Work<'s>,
        scrutinee: Value,
        closure: ClosureNode,
        made: Option<Closure>,
    ) -> Result<Control, Wrong> {
        if let Some((number, given)) = self.taken(work, scrutinee)? {
            let branch = self.branch(work, closure, Arm::Constructor(number))?;
            // The default branch binds no field.
            return Ok(Control::Enter(self.under_fields(
                work,
                closure.instance,
                branch,
                closure.environment,
                given,
            )?));
        }
        let made = made.unwrap_or_else(|| self.region.closure(closure));
        Ok(Control::Return(
            self.eliminated(scrutinee, Elimination::Match(made))?,
        ))
    }

    /// The value with what is suspended computed and a solved unknown at
    /// its head replaced. No definition is opened. O(1) where each cell
    /// on the way is filled.
    pub(crate) fn force(&mut self, work: &Work<'s>, mut value: Value) -> Result<Value, Wrong> {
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
                    if matches!(self.region.neutrals[neutral.0].head, Head::Unknown(_)) =>
                {
                    self.region.neutrals[neutral.0].unfolded
                }
                _ => return Ok(value),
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
    pub(crate) fn unfolded(
        &mut self,
        work: &Work<'s>,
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
    /// tries each step as written (`convert.rs`, `opened`). Where the
    /// cell holds the weak head, the step is made again: two calls that
    /// meet at one call are then one as written there, and neither is
    /// computed to its end a second time (Lean keeps the weak head of a
    /// term and makes each step of `lazy_delta_reduction` again). What
    /// the step gives has the same weak head, kept in its cell, so each
    /// step after it costs a step too.
    ///
    /// Time: one step of the head, each time it is asked.
    pub(crate) fn stepped(
        &mut self,
        work: &Work<'s>,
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
        if let Value::Neutral(next) = step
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
    /// nothing.
    fn unfold(
        &mut self,
        work: &Work<'s>,
        neutral: Neutral,
        measure: u32,
        computed: bool,
    ) -> Result<Control, Wrong> {
        // What is read from here on says whether the step is kept.
        let since = self.region.since();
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
            && (self.shortcuts.computing || !call.is_definition())
        {
            let opened = self.region.reserve(call.operands as usize);
            self.pending.push(Pending::Operand {
                neutral,
                opened,
                position: 0,
                since,
            });
            self.pending.push(self.opening());
            return Ok(Control::Return(self.operand(&call, 0)?));
        }
        // A call of a definition that unfolds only on closed arguments
        // opens here where they are closed as they stand; otherwise a rule
        // that compares, which computes them, opens it (`convert.rs`,
        // `held_step`).
        if let (Some(of), Some(Elimination::Apply(arguments))) = (node.of, node.elimination)
            && let crate::rules::value::NeutralNode {
                head: Head::Definition(mention),
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && self.only_when_closed(work, mention.global())
            && !self.closed_as_they_stand(arguments)?
        {
            return Ok(Control::Kept(neutral));
        }
        if let (Some(of), Some(Elimination::Apply(arguments))) = (node.of, node.elimination)
            && let crate::rules::value::NeutralNode {
                head: Head::Join(sequence, cursor),
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && let (_, _, Ends::Rest(_)) =
                self.join_statement(work, self.region.closures[sequence.0], cursor)?
        {
            // What the label's rest gives is the value of the call itself:
            // nothing of the call is left to run on it.
            self.pending.push(Pending::Unfolded { neutral, since });
            return self.label_called(work, sequence, cursor, of, arguments);
        }
        if let (Some(of), Some(Elimination::Apply(arguments))) = (node.of, node.elimination)
            && let crate::rules::value::NeutralNode {
                head: head @ (Head::Definition { .. } | Head::Join(..)),
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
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
                        let start = self.region.frames[frame.0].start;
                        self.region.give(start, Value::Neutral(neutral));
                        self.pending.push(Pending::Opened { neutral, since });
                        Control::Enter(ClosureNode {
                            instance: node.instance,
                            term: value,
                            environment: Environment::of(node.environment, frame, 1),
                        })
                    }
                    // A label opens where it is called (`label_called`);
                    // one whose turns wait ends by no order of the logic.
                    (_, _, Ends::Unbounded | Ends::Waits { .. } | Ends::Rest(_)) => {
                        Control::Kept(neutral)
                    }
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
            (None, Head::Definition(mention)) => {
                match self.declaration(work, mention.global(), Part::Body) {
                    Some(Declaration::Definition { body, .. }) => {
                        self.pending.push(Pending::Opened { neutral, since });
                        Control::Enter(ClosureNode {
                            instance: mention.reading(),
                            term: body,
                            environment: Environment::EMPTY,
                        })
                    }
                    Some(Declaration::Declared { .. }) => Control::Kept(neutral),
                    _ => return Err(Wrong::Malformed),
                }
            }
        })
    }

    /// What a reading that began at `start` read that may change, the
    /// unknowns asked of `run` (`Region::reads_since`).
    pub(crate) fn reads_since(
        &self,
        work: &Work<'s>,
        start: ReadingStart,
    ) -> Option<crate::rules::answers::Reads> {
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
    pub(crate) fn waits_on_its_head(&self, work: &Work<'s>, neutral: Neutral) -> bool {
        let node = &self.region.neutrals[neutral.0];
        node.plain
            && match node.head {
                Head::Local(local) => self.region.locals[local.0].value.is_none(),
                Head::Unknown(flexible) => work
                    .solution(self.region.flexibles[flexible.0].unknown)
                    .is_none(),
                _ => false,
            }
    }

    /// Whether a neutral is kept as waiting, while what was read when it
    /// was found to still holds: by evaluation, or, where `compared`, by
    /// every rule that compares too (`Region::stuck`). What it rested on
    /// is read again. A neutral whose head is an unknown hangs on it.
    pub(crate) fn waits(&mut self, work: &Work<'s>, neutral: Neutral, compared: bool) -> bool {
        if !self.shortcuts.stuck {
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
    pub(crate) fn keep_waiting(
        &mut self,
        work: &Work<'s>,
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
        if let (Some(reads), Head::Unknown(flexible)) =
            (&mut reads, self.region.neutrals[neutral.0].head)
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
    /// way is found through it (`computation.rs`). What is found here
    /// may read a variable a branch defined, so it is kept as an answer
    /// (`Region::through`).
    fn towards_weak_head(&mut self, work: &Work<'s>, neutral: Neutral) -> Control {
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
        if self.shortcuts.through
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

    /// The next argument of a call of a definition, from a measure on,
    /// that stands at a parameter its list names, with the measure after
    /// it. A call does not unfold where such an argument is a projection
    /// or an application of a variable that waits (`language/syntax.md`,
    /// Termination): the call goes down by it without taking a
    /// constructor apart, so opening it would open the next call, and
    /// the one after, with no end. O(the measures passed over).
    fn measured(
        &self,
        work: &Work<'s>,
        head: Head,
        arguments: Arguments,
        measure: u32,
    ) -> Result<Option<(Value, u32)>, Wrong> {
        let next = |positions: &mut dyn Iterator<Item = Option<u32>>| {
            for (index, position) in positions.enumerate().skip(measure as usize) {
                if let Some(position) = position
                    && position < arguments.count
                    && let Some(argument) = self.region.value(arguments.start + position)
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
                    (_, _, Ends::Unbounded | Ends::Waits { .. } | Ends::Rest(_)) => None,
                }
            }
            _ => None,
        })
    }

    /// The type, the function and how it ends of the join point a
    /// sequence binds at a cursor. O(1).
    pub(crate) fn join_statement<'a>(
        &'a self,
        work: &'a Work<'s>,
        sequence: ClosureNode,
        cursor: u32,
    ) -> Result<(Term, Term, Ends<'a>), Wrong>
    where
        's: 'a,
    {
        let Form::Sequence { statements, .. } = self.form(work, sequence.instance, sequence.term)
        else {
            return Err(Wrong::Malformed);
        };
        match statements.read(statements.at(cursor)) {
            Some((
                SequenceStatement::Join {
                    type_, value, ends, ..
                },
                _,
            )) => Ok((type_, value, ends)),
            _ => Err(Wrong::Malformed),
        }
    }

    /// What an elimination comes to on a value.
    pub(crate) fn eliminate_value(
        &mut self,
        work: &Work<'s>,
        value: Value,
        elimination: Elimination,
    ) -> Result<Value, Wrong> {
        let waiting = Pending::Eliminate(elimination);
        let value = self.machine(work, Some(waiting), Control::Return(value))?;
        Ok(self.read(value))
    }

    /// The value with definitions and bindings opened until its head is
    /// none.
    pub(crate) fn weak_head(&mut self, work: &Work<'s>, value: Value) -> Result<Value, Wrong> {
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
    pub(crate) fn flexible(&self, value: Value) -> Option<Unknown> {
        match value {
            Value::Unknown(flexible) => Some(self.region.flexibles[flexible.0].unknown),
            Value::Neutral(neutral) => match self.region.neutrals[neutral.0].head {
                Head::Unknown(flexible) => Some(self.region.flexibles[flexible.0].unknown),
                _ => None,
            },
            _ => None,
        }
    }
}

/// The branch a statement that takes a value apart takes for another
/// constructor than its own: that constructor's, which `own` finds
/// among those it holds, or the default one, with its arm. O(the
/// lookup).
pub(crate) fn other_arm(
    own: impl FnOnce(u32) -> Option<luminus_terms::Branch>,
    default: Option<luminus_terms::Branch>,
    number: u32,
) -> Option<(Arm, luminus_terms::Branch)> {
    match own(number) {
        Some(branch) => Some((Arm::Constructor(number), branch)),
        None => default.map(|branch| (Arm::Default, branch)),
    }
}
