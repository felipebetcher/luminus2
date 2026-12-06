//! The kind of a function type as the rules read it: its value, the class
//! it states, and the entry of a kind not found yet, which a rule that
//! branches on the kind waits on.
//!
//! Time: O(1) for each read. Space: none.

use crate::evaluate::Kinding;
use crate::layer::Converting;
use crate::types::telescope::Telescope;
use crate::value::ClosureNode;
use crate::value::Value;
use crate::value::{Least, Standing};
use luminus_terms::Kind;
use luminus_terms::Kinded;
use luminus_terms::Unknown;
use luminus_work::entries::Entry;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Converting<'s> {
    /// The kind of a function or of a function type, as far as it is
    /// found. This is the one read of a kind: every rule that needs one
    /// comes through it (`kind_read`, `kind_of_class`, `kind_waits`).
    pub(crate) fn kind_now(&mut self, closure: ClosureNode) -> Result<Kinding, Wrong> {
        Ok(match self.state().shape(self.work(), closure)?.0 {
            Kinded::Is(kind) => Kinding::Is(kind),
            Kinded::Waits(unknown) => match self.kind_standing(unknown) {
                Some(Standing::Final(kind)) => Kinding::Is(kind),
                Some(Standing::Least(least)) => Kinding::Least(least, unknown),
                None => Kinding::Waits(unknown),
            },
        })
    }

    /// The kind of a function or of a function type for a rule that
    /// branches on it: the rule waits where the kind does, and where it
    /// is the least so far, which is no answer yet.
    pub(crate) fn kind_read(&mut self, closure: ClosureNode) -> Rule<Kind> {
        match self.kind_now(closure)? {
            Kinding::Is(kind) => Ok(kind),
            Kinding::Least(_, unknown) | Kinding::Waits(unknown) => Err(Refusal::Stuck(unknown)),
        }
    }

    /// The kind of a function type for its class: a class read from a
    /// kind that is the least so far is not final.
    pub(crate) fn kind_of_class(&mut self, closure: ClosureNode) -> Rule<Kind> {
        match self.kind_now(closure)? {
            Kinding::Is(kind) => Ok(kind),
            Kinding::Least(least, _) => Ok(least.noted(self.state_mut().values())),
            Kinding::Waits(unknown) => Err(Refusal::Stuck(unknown)),
        }
    }

    /// A kind as a term holds it, for a judgment owed of its class: one
    /// that is the least so far, as it reads a `type` that lacks
    /// constructors, is not final, so the judgment is owed to the end of
    /// the block (`answered`); one not found waits.
    pub(crate) fn kind_owed(&mut self, kind: Kinded<Unknown>) -> Rule<Kind> {
        let unknown = match kind {
            Kinded::Is(kind) => return Ok(kind),
            Kinded::Waits(unknown) => unknown,
        };
        match self.kind_standing(unknown) {
            Some(Standing::Final(kind)) => Ok(kind),
            Some(Standing::Least(least)) => Ok(least.noted(self.state_mut().values())),
            None => Err(Refusal::Stuck(unknown)),
        }
    }

    /// The kind of the function type of a telescope, for a rule that
    /// branches on it.
    ///
    /// # Errors
    ///
    /// The unknown the kind waits on.
    pub fn telescope_kind(&mut self, telescope: &Telescope) -> Rule<Kind> {
        match telescope.kind() {
            Some(kind) => Ok(kind),
            None => {
                let closure = self.state().region()[telescope.closure()];
                self.kind_read(closure)
            }
        }
    }

    /// The kind an entry stands for, final or the least so far: none
    /// while the classes it rests on wait on an open entry. O(1).
    pub(crate) fn kind_standing(&mut self, unknown: Unknown) -> Option<Standing<Kind>> {
        let Entry::Kind { last } = self.entries().row(unknown) else {
            return None;
        };
        let kind = self.work().kind_found(unknown)?;
        Some(match last {
            true => Standing::Final(kind),
            false => Standing::Least(Least::new(kind)),
        })
    }

    /// The type of an open entry; none for one of a kind, or given up.
    /// O(1).
    pub fn entry_type(&self, unknown: Unknown) -> Option<Value> {
        self.entries().type_of(unknown)
    }
}
