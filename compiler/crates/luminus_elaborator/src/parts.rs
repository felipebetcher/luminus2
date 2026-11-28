//! The one driver of a rule whose premises are parts (`luminus_kernel`,
//! `parts.rs`): `cast`, `ap`, the address of a field, the cut, the mend,
//! a list, an array, a list of cells seen as an array, the address of a
//! view and a move of one. Its caller
//! walks each part the rule asks; a comparison that waits is answered
//! from its pairs as a call's is (`unify::undecided`), kept to be asked
//! again where it still waits, and the rule goes on from that step.
//!
//! Time and space: what the parts cost, and O(1) for each step.

use luminus_kernel::{Expected, PartStep, Parts, Typed};

use crate::elaboration::{Elab, Elaborator};

/// The rule driven from its first step to the part typed: `part` walks
/// each part the rule asks, given which part and the type it asks the
/// part at, where it asks one.
pub(crate) fn driven<'s, P: Parts>(
    check: &mut Elaborator<'s>,
    mut step: PartStep<P>,
    mut part: impl FnMut(&mut Elaborator<'s>, P::Part, Option<Expected>) -> Elab<Typed>,
) -> Elab<Typed> {
    loop {
        step = match step {
            PartStep::Asks(asking) => {
                let given = part(check, asking.part(), asking.expected())?;
                asking.answer(check, given)?
            }
            PartStep::Waits(waiting) => crate::unify::went_on(check, *waiting)?,
            PartStep::Typed(typed) => return Ok(typed),
        }
    }
}

/// The type a part is asked at, for a part the rule asks at one.
pub(crate) fn asked(expected: Option<Expected>) -> Elab<Expected> {
    Ok(expected.ok_or(luminus_kernel::Wrong::Malformed)?)
}
