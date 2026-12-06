//! The count's reading of the paths of a member: what the replay of a
//! finished statement (`replay.rs`) and the search's index of a statement
//! in work (`luminus_checker_state`, `path_index.rs`) both read the log by,
//! stated once.
//!
//! **Where control gets** is one fold (`skeleton.rs`): the replay runs it
//! forward over the member, and the index over each record, with a trail.
//!
//! **Rule 5.** A path that holds a value of a type no constructor of
//! which can be built has ended (`language/syntax.md`, A path that has
//! ended; `language/theory.md`, Rules, rule 5). A binding ends its path
//! where the type of its local is never built, read under the refinement
//! in force where it was bound (`binding_ends`): the replay stands under
//! that refinement where it reads the binding, and the index, which reads
//! the binding later, puts it in force again (`binding_ends_logged`).
//!
//! Time: `binding_ends`, that of `built` (kept in the memo of the walk);
//! `binding_ends_logged` adds, where the refinement in force is another,
//! O(the refinements between the two) twice. Space: nothing.

pub mod skeleton;

use crate::layer::Counting;
use crate::log::Event;
use crate::value::Local;
use luminus_conversion::built::Built;
use luminus_conversion::for_rules::ConvertingForRules;
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::{Refusal, Rule};

impl<'s> Counting<'s> {
    /// Whether the binding of `local` ends its path (rule 5), under the
    /// refinement in force.
    ///
    /// # Errors
    ///
    /// The unknown the type of the local waits on, and what `built`
    /// refuses.
    pub fn binding_ends(&mut self, local: Local) -> Rule<bool> {
        let type_ = self.state().region()[local].type_();
        Ok(self.built(type_)? == Built::Never)
    }

    /// Whether the binding logged at `at` ends its path, under the
    /// refinement in force where it was bound: none where its type waits
    /// on an unknown, and false where `built` refuses otherwise, as the
    /// replay reads it, and for an event that binds nothing.
    pub fn binding_ends_logged(&mut self, at: u32) -> Option<bool> {
        let Event::Bind { local, refined, .. } = self.count.events[at as usize] else {
            return Some(false);
        };
        let in_force = self.state().region().refined();
        let ends = if in_force == refined {
            self.binding_ends(local)
        } else {
            self.refine_to(refined);
            let ends = self.binding_ends(local);
            self.refine_to(in_force);
            ends
        };
        match ends {
            Err(Refusal::Stuck(_)) => None,
            ends => Some(matches!(ends, Ok(true))),
        }
    }
}
