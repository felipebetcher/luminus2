//! The one driver of a rule whose premises are parts (`luminus_rules`,
//! `parts.rs`): `cast`, `ap`, the address of a field, the cut, the mend,
//! a list, an array, a list of cells seen as an array, the address of a
//! view and a move of one. Its caller
//! walks each part the rule asks; a comparison that waits is answered
//! from its pairs as a call's is (`unify::undecided`), kept to be asked
//! again where it still waits, and the rule goes on from that step.
//!
//! What the rule reads of a part (its address, its content, its part)
//! is read where the step stands: the rule cannot wait, since the rest
//! of the block is read under what it gives. Where that reading meets
//! unknowns (`PartStep::Rests`), each part of a loop's head they reach is
//! kept, through the one door of a step that cannot wait
//! (`heads::kept_where_read`), and the rule reads the part again; where
//! they reach none the rule cannot go on, and refuses with the unknown.
//! So no driver hands a rule a part whose reading rests on a part not
//! kept: the step that reads is the only one that takes the part, and it
//! answers `Rests` before it takes anything.
//!
//! Time and space: what the parts cost, and O(1) for each step, and a
//! reading again for each round that keeps a part.

use luminus_rules::HoldsTyping;
use luminus_rules::{Expected, PartStep, Parts, Typed};

use luminus_checker_state::checker::Stopping;

/// The rule driven from its first step to the part typed: `part` walks
/// each part the rule asks, given which part and the type it asks the
/// part at, where it asks one.
pub fn driven<'s, L: crate::view::HoldsAsking<'s>, P: Parts>(
    check: &mut L,
    mut step: PartStep<P>,
    mut part: impl FnMut(&mut L, P::Part, Option<Expected>) -> Stopping<Typed>,
) -> Stopping<Typed> {
    loop {
        step = match step {
            PartStep::Asks(asking) => {
                let given = part(check, asking.part(), asking.expected())?;
                asking.answer(&mut check.asking().typing(), given)?
            }
            PartStep::Waits(waiting) => crate::unify::went_on(&mut check.asking(), *waiting)?,
            PartStep::Rests(rests) => {
                if crate::heads::kept_where_read(&mut check.asking(), rests.met())? {
                    rests.again(&mut check.asking().typing())?
                } else {
                    return Err(rests.refused(&mut check.asking().typing()).into());
                }
            }
            PartStep::Typed(typed) => return Ok(typed),
        }
    }
}

/// The type a part is asked at, for a part the rule asks at one.
pub fn asked(expected: Option<Expected>) -> Stopping<Expected> {
    Ok(expected.ok_or(luminus_rules::Wrong::malformed())?)
}
