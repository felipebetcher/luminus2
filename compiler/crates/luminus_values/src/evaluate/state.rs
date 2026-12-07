//! The state of one check, apart from who runs it: the region it holds,
//! the sources it reads, where the rules stand in the block in work, and
//! what the definition in work spends.
//!
//! What a check spends only refuses: the steps of the check
//! (`Limits::steps`), its bytes (`Limits::space`), and the stack its
//! walks nest on (`nested`), and no depth. A mark keeps what nests, by
//! a copy, to come back to (`mark`, `back`).
//!
//! Time: O(1) for each read and each step spent; a mark, O(1).

use crate::evaluate::machine::Pending;
use crate::limits::{Bounds, Shortcut, Wrong};
use crate::value::{Global, Instance, InstanceNode, Region, Source};
use luminus_structures::{GrowingStack, deeper};
use luminus_terms::{Block, Declaration, Read};
use std::fmt::Debug;
use std::sync::Arc;

pub(super) struct SourceNode<'s> {
    /// None for the block in work.
    pub(super) block: Option<&'s Arc<Block>>,
    /// For each slot of the block's imports read so far, what it names.
    pub(super) resolved: Vec<Option<Global>>,
}

/// The state of the check apart from the region, whose marks are
/// `Values`'.
impl<'s> luminus_structures::Part for State<'s> {
    type Mark = StateMark<'s>;

    /// The state to come back to (`Typing::mark_whole`), apart from the
    /// region: what nests, by a copy. The steps spent since stay spent:
    /// an attempt given up was work done. The blocks read stay read: each
    /// is a source the answers kept by block are keyed by, which outlive
    /// a rollback, so a source is never numbered again for another. The stack the walks nest on is as deep again once the walk
    /// that took the mark returns to it, whatever ended what it called.
    fn mark(&mut self) -> StateMark<'s> {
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

    fn keep(&mut self, _: StateMark<'s>) {}

    fn back(&mut self, mark: StateMark<'s>) {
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
    pub(super) sources: Vec<SourceNode<'s>>,
    /// The reading of the block in work.
    pub(crate) root: Instance,
    /// What the definition in work spends (`within`): its budgets, which
    /// only refuse, and the tuning.
    pub(crate) bounds: Bounds,
    /// The steps left of the budget.
    steps: u64,
    /// The stack the walks of the check nest on (`nested`).
    stack: GrowingStack,
    /// The stack of the machine of evaluation: empty between two runs
    /// of it.
    pub(super) pending: Vec<Pending>,
    /// Whether a function the rules compute is read as one: computed in
    /// binary, and a head of the arithmetic of conversion. The check of
    /// the equations that define such a function turns it off, so that
    /// the definition alone answers (`known.rs`, `stated_computed`).
    pub(crate) computing: bool,
    /// How many young nodes the last collection of the run in work
    /// left.
    pub(super) alive: usize,
    /// How many nodes the collections of the run in work dropped: with
    /// those it still holds, what the run made.
    pub(super) dropped: usize,
    /// Whether a run of the machine is in work: a run that begins then
    /// is inside a turn of it, whatever its stack holds.
    pub(super) running: bool,
    /// The source of each block of types the rules write themselves, once
    /// it is read, by the address of the block.
    pub(super) own_blocks: Vec<(*const Block, Source)>,
    /// Where the rules stand on the clock of the block in work.
    standing: Standing,
}

/// Where the rules stand in the block in work: after all it wrote, with
/// the `type` whose constructors are being written, which whoever drives
/// the rules says (`luminus_rules`, `Check::declare_former`).
#[derive(Clone, Copy, Debug)]
struct Standing {
    /// The `type` whose constructors are being written, which lacks some
    /// of them: its class is not final.
    forming: Option<luminus_terms::Member>,
}

impl Standing {
    const AFTER_ALL: Self = Self { forming: None };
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

    /// Whether a `type` has every constructor it will have where the
    /// rules stand: one of the block in work that is being given them is
    /// read as what it is so far (`Least`). O(1).
    #[inline]
    pub fn former_standing(&self, former: crate::value::Global) -> crate::readings::Standing<()> {
        match self.own(former) && self.standing.forming == Some(former.member()) {
            true => crate::readings::Standing::Least(crate::readings::Least::new(())),
            false => crate::readings::Standing::Final(()),
        }
    }

    /// What a member of the block in work is where the rules stand,
    /// after all the block wrote: none before it is written. A
    /// definition declared ahead is told apart by whether its cycle is
    /// whole (`whole`). O(1).
    pub(super) fn declared_here(
        &self,
        root: &impl Read,
        member: luminus_terms::Member,
    ) -> Option<Declaration> {
        root.written(member)?;
        root.declaration(member)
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
    pub(super) fn nested<T, E: From<Wrong>>(
        &mut self,
        inside: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        deeper(self, |state| &mut state.stack, inside)
            .unwrap_or_else(|| Err(Wrong::Bound(crate::limits::Budget::Stack).into()))
    }
}
