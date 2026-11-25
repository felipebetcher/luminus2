//! What a step of `Unify` waits on (`rename.rs`, `Unification::Waits`):
//! the holes the reading of the pair met and could not go past, in the
//! order it met them. The rule waits on the first its reading lacks
//! (`unify.rs`, `read_told`), which is enough where that hole is the one
//! the reading was blocked on: no reading answers while it stays open
//! (`../proof/Necessity.v`, `waiting_on_the_first_is_enough`). So a list
//! is made only by what the reading met, never by a hole put first by
//! hand: the hole a step solves is never one of them, since the reading
//! of the pair as it stands takes it as flexible whether it is told or
//! not, and telling it unblocks nothing.
//!
//! How a blocked step is woken elsewhere: Lean 4 reads the one
//! metavariable that blocks a reduction off the walk itself
//! (`getStuckMVar?`, `Lean/Meta/WHNF.lean`); the elaboration zoo blocks a
//! check on the head meta of its type, forced, and blocks it again on the
//! next one when retried (`06-first-class-poly`, `addBlocking`,
//! `retryCheck`); Agda blocks an assignment on any meta of its right side
//! or the meta assigned (`Agda.TypeChecking.MetaVars`, `assign`,
//! `unblockOnAnyMetaIn`, `addOrUnblocker`), and wakes it on any
//! (`Agda.Syntax.Internal.Blockers`). Waiting on one hole is sound only
//! where the list's first is the hole the walk stopped at.
//!
//! Time: O(the holes met), each a word of the run's region.

use luminus_rules::{Array, Hole};

use luminus_checker::World;

/// The holes a step of `Unify` met and could not go past, in the order
/// met; none where it waits on nothing.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Blocked(Array<Hole>);

impl Blocked {
    /// A hole met whose mention cannot be written until it, or the hole at
    /// the head of a value of its scope, `heads`, is told.
    pub(crate) fn met(met: Hole, heads: Array<Hole>, world: &World<'_>) -> Blocked {
        let mut holes = Array::of([met], world);
        for &hole in heads.read(world) {
            holes = holes.with(hole, world);
        }
        Blocked(holes)
    }

    /// Holes at the heads of the pair that the reading cannot go past: a
    /// hole its rule decides, one the run filled, a kind hole, or a hole
    /// told that reads through to the one solved. A flexible hole the step
    /// solves is none of them.
    pub(crate) fn at_heads(holes: Array<Hole>) -> Blocked {
        Blocked(holes)
    }

    /// A flexible side whose spine is no pattern: it is postponed until the
    /// hole `flexible` is told, or the hole at the head of a value of its
    /// scope or spine, `heads`. Either unblocks it; the rule waits on
    /// `flexible` first.
    pub(crate) fn postponed(flexible: Hole, heads: Array<Hole>, world: &World<'_>) -> Blocked {
        Blocked::met(flexible, heads, world)
    }

    /// What `self` met, then what `later` met.
    pub(crate) fn then(self, later: Blocked, world: &World<'_>) -> Blocked {
        let mut holes = self.0;
        for &hole in later.0.read(world) {
            holes = holes.with(hole, world);
        }
        Blocked(holes)
    }

    /// The first hole met alone.
    pub(crate) fn first(self, world: &World<'_>) -> Blocked {
        match self.0.read(world).first() {
            Some(&hole) => Blocked(Array::of([hole], world)),
            None => self,
        }
    }

    /// The holes, in the order met.
    pub(crate) fn holes(self) -> Array<Hole> {
        self.0
    }
}
