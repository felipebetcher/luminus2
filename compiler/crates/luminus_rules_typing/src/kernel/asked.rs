//! The parts of evidence a finished term holds, each handed to its rule
//! as the rule asks for it (`language/proofs.md`, Proofs).
//!
//! A form that carries evidence holds parts whose number its rule decides
//! by what its answer read: the hypotheses a certificate names, the facts
//! a judgment's walk asks, the proof a `match` on a quotient owes. A rule
//! asks its driver for each part it reads, by its place, and the driver
//! of a finished term (`walk.rs`) hands it through one `Asked` for the
//! form; when the rule ends, a part the term holds and the rule never
//! asked for is one its answer did not read, and the term is refused
//! (`Wrong::Unread`). So a term says no more than was checked, and the
//! comparison is made once, here, for every form: a rule only asks. The
//! driver of a checker writes what is asked, so what it writes holds
//! each part once.
//!
//! A part is a place of the term, not a term: a frozen block holds a
//! structure once, so the same hypothesis at two places is one term, and
//! a mark on the term would read both as read.
//!
//! Time: O(1) for each part asked and O(the parts) at the end. Space: a
//! bit for each part.

use luminus_rules_block_in_work::run::Wrong;

/// The parts of one form, and which its rule asked for.
pub(crate) struct Asked {
    asked: Vec<bool>,
}

impl Asked {
    /// A form that holds `parts` parts of evidence.
    pub(crate) fn new(parts: usize) -> Self {
        Self {
            asked: vec![false; parts],
        }
    }

    /// The rule asks for the part at `place`.
    ///
    /// # Errors
    ///
    /// `Malformed` where the term holds no part there.
    pub(crate) fn ask(&mut self, place: usize) -> Result<(), Wrong> {
        *self.asked.get_mut(place).ok_or(Wrong::malformed())? = true;
        Ok(())
    }

    /// The rule has ended.
    ///
    /// # Errors
    ///
    /// `Unread` where the term holds a part the rule did not ask for.
    pub(crate) fn whole(&self) -> Result<(), Wrong> {
        if self.asked.iter().all(|&asked| asked) {
            Ok(())
        } else {
            Err(Wrong::Unread)
        }
    }
}
