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
//! **Spending.** A use fills the slot of what it read where it holds it
//! once (`fills`): a part held `free`, as a pointer copied out of a
//! record, fills none. How it holds it is how the whole it read is held,
//! then each field read, by its type and its mark (`held_through`). A
//! use spends a slot where the slot it fills and that one meet: they are
//! one, or one holds the other (`spends`). The replay keeps the slots it
//! filled as a tree, where a slot meets those above and below it
//! (`replay/uses.rs`, `consume`); the index asks of each use on the path.
//! Opening a record uses nothing of it, as each field is used through
//! the name the pattern gives it; a record of no field has no name to
//! carry its use, and opening it uses it whole (`opening_uses`).
//!
//! Time: `binding_ends`, that of `built` (kept in the memo of the walk);
//! `binding_ends_logged` adds, where the refinement in force is another,
//! O(the refinements between the two) twice; `held_through`, the class
//! of each field read; `spends`, O(the fields of the shorter path), and
//! `held_through` where the two meet; `opening_uses`, a lookup of the
//! record. Space: nothing.

use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
pub mod index;
pub(crate) mod skeleton;

use crate::layer::Counting;
use crate::log::CountKept;
use crate::log::Event;
use crate::value::{Local, Origin, Value};
use luminus_rules_block_in_work::run::{Refusal, Rule};
use luminus_rules_conversion::built::Built;
use luminus_rules_conversion::class::{Answered, Held};
use luminus_rules_conversion::layer::Aside;
use luminus_terms::Class;

impl<'s> Counting<'_, 's> {
    /// Whether the binding of `local` ends its path (rule 5), under the
    /// refinement in force.
    ///
    /// # Errors
    ///
    /// The unknown the type of the local waits on, and what `built`
    /// refuses.
    pub fn binding_ends(&mut self, local: Local) -> Rule<bool> {
        let type_ = self.machine.region()[local].type_();
        Ok(self.converting().built(type_)? == Built::Never)
    }

    /// Whether the binding logged at `at` ends its path, under the
    /// refinement in force where it was bound: none where its type waits
    /// on an unknown or reads what is only the least so far of the block
    /// in work, and false where `built` refuses otherwise, as the replay
    /// reads it, and for an event that binds nothing. The index asks it
    /// whenever it reads the log, in the middle of any reading: what the
    /// walk notes, a read not final and the unknowns met, is taken back,
    /// so no answer around rests on a question the count asked for
    /// itself.
    pub(crate) fn binding_ends_logged(&mut self, at: u32) -> Option<bool> {
        let Event::Bind { local, refined, .. } = self.count.events()[at as usize] else {
            return Some(false);
        };
        let in_force = self.machine.region().refined();
        let met = self.machine.region().met_mark();
        let ends = self.answered(|check| {
            if in_force == refined {
                check.binding_ends(local)
            } else {
                check.converting().refine_to(refined);
                let ends = check.binding_ends(local);
                check.converting().refine_to(in_force);
                ends
            }
        });
        self.machine.values().unmet(met);
        match ends {
            Answered::NotFinal(_) | Answered::Final(Err(Refusal::Stuck(_))) => None,
            Answered::Final(ends) => Some(matches!(ends, Ok(true))),
        }
    }

    /// How a use holds what it read: the whole it read held `whole`, then
    /// each field read, the first read first, by its type and its mark.
    ///
    /// # Errors
    ///
    /// What `held` refuses.
    pub(crate) fn held_through(
        &mut self,
        whole: Held,
        read: &[(u32, Value, Option<Class>)],
    ) -> Rule<Held> {
        let mut held = whole;
        for &(_, type_, mark) in read {
            held = self.converting().held(mark, type_, held)?;
        }
        Ok(held)
    }

    /// How a local is held where it is bound, held `held` by its class
    /// there: a constant is made again at each mention
    /// (`language/values.md`, In code that runs), and what the checker
    /// computes counts nothing, so either is held free, but where it is
    /// a ghost. `computed` is logged with its binding (`Event::Bind`).
    // tidy(decides origin_constant): a mention of a key is made again, and counts no use
    pub(crate) fn held_bound(&self, local: Local, held: Held, computed: bool) -> Held {
        match (self.machine.region()[local].origin(), held) {
            (_, Held::Ghost) => Held::Ghost,
            (Origin::Constant, _) => Held::Free,
            _ if computed => Held::Free,
            (_, held) => held,
        }
    }

    /// Whether opening a record of type `type_` into names uses it whole:
    /// where it has no field.
    ///
    /// # Errors
    ///
    /// What reading the record of the type refuses.
    pub(crate) fn opening_uses(&mut self, type_: Value) -> Rule<bool> {
        Ok(self
            .converting()
            .record(type_)?
            .is_some_and(|record| record.fields() == 0))
    }
}

/// Whether a use that holds what it read so fills its slot, which no
/// other use on its path may fill: it holds it once.
#[must_use]
pub(crate) fn fills(held: Held) -> bool {
    held.once()
}

/// Whether a use that read the fields `read` of a local, the first read
/// first, spends the slot of the field path `path` of it: the two slots
/// meet, one is the other or holds it, and the use fills its slot.
/// `held` says how the use holds what it read, asked only where the two
/// meet.
///
/// # Errors
///
/// What `held` refuses.
fn spends(
    read: &[(u32, Value, Option<Class>)],
    path: &[u32],
    held: impl FnOnce(&[(u32, Value, Option<Class>)]) -> Rule<Held>,
) -> Rule<bool> {
    if !read.iter().zip(path).all(|(one, other)| one.0 == *other) {
        return Ok(false);
    }
    Ok(fills(held(read)?))
}

impl CountKept {
    /// Whether the binding logged at `at` stands where the checker
    /// computes, false for an event that binds nothing.
    fn bound_where_computed(&self, at: u32) -> bool {
        matches!(
            self.events().get(at as usize),
            Some(Event::Bind { computed: true, .. })
        )
    }
}
