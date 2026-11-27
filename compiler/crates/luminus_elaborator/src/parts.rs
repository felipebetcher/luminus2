//! The one driver of a rule whose premises are parts (`luminus_kernel`,
//! `parts.rs`): `cast`, `ap`, the address of a field, the cut, the mend,
//! a list, an array and a list of cells seen as an array. Its caller
//! walks each part the rule asks; a comparison that waits is answered
//! from its pairs as a call's is (`unify::undecided`), kept to be asked
//! again where it still waits, and the rule goes on from that step.
//!
//! Time and space: what the parts cost, and O(1) for each step.

use luminus_kernel::{Expected, PartStep, Parts, Typed};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Elaboration};

/// The rule driven from its first step to the part typed: `part` walks
/// each part the rule asks, given which part and the type it asks the
/// part at, where it asks one.
pub(crate) fn driven<'s, P: Parts<'s, Elaboration<'s>>>(
    check: &mut Ck<'s>,
    mut step: PartStep<'s, Elaboration<'s>, P>,
    mut part: impl FnMut(&mut Ck<'s>, P::Part, Option<Expected<Unknown>>) -> Elab<Typed<Unknown>>,
) -> Elab<Typed<Unknown>> {
    loop {
        step = match step {
            PartStep::Asks(asking) => {
                let given = part(check, asking.part(), asking.expected())?;
                asking.answer(check, given)?
            }
            PartStep::Waits(waiting) => {
                let comparison = Some(waiting.comparison());
                let answer = crate::unify::undecided(check, waiting.blocked(), comparison)?;
                waiting.answered(check, answer)?
            }
            PartStep::Typed(typed) => return Ok(typed),
        }
    }
}

/// The type a part is asked at, for a part the rule asks at one.
pub(crate) fn asked(expected: Option<Expected<Unknown>>) -> Elab<Expected<Unknown>> {
    Ok(expected.ok_or(luminus_kernel::Wrong::Malformed)?)
}
