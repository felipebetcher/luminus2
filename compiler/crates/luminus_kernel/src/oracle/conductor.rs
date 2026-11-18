//! The admission of a block, conducted on the machine (`luminus_machine`):
//! the block is the question the conductor asks, and the rules that check
//! it run as the machine's rules, sharing the check as their world.
//!
//! The rules move onto the machine from the top of the walk down
//! (`scratchpad/kernel-on-machine/`): the rule of the block checks its
//! members inside one step, by the walk the kernel had.
//!
//! Time: what the check costs, and a step of the machine.

use luminus_machine::{Ending, Machine};
use luminus_rules::{NothingIn, Rules as _, Value, ValueId, World, asked, rule};
use luminus_terms::Block;

use crate::oracle::admit::{Admission, Kernel, Reading, Refused};
use crate::rules::check::Check;

/// The block in work, as the conductor asks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct AdmitBlock;

impl Value for AdmitBlock {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> AdmitBlock {
        AdmitBlock
    }
}

impl luminus_rules::Question for AdmitBlock {
    type Answer = ();
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// What the rules of an admission share: the check, the block it reads,
/// and what the walk of its members answered.
struct Admitting<'s, 'b, T: Reading<'s>> {
    check: Check<'s, Admission<'s, T>>,
    block: &'b Block,
    walked: Option<Result<(), Refused>>,
}

/// The rule of the block: its members checked.
#[rule]
fn admit_block<'s, 'b, T: Reading<'s>>(
    _: AdmitBlock,
    world: &World<Admitting<'s, 'b, T>>,
) -> Result<(), luminus_rules::Refusal> {
    world.with(|admitting| {
        let walked = Kernel::check_members(&mut admitting.check, admitting.block);
        admitting.walked = Some(walked);
    });
    Ok(())
}

/// The members of `block` checked on the machine: the check given back,
/// and what its walk answered.
pub(crate) fn walk<'s, T: Reading<'s>>(
    check: Check<'s, Admission<'s, T>>,
    block: &Block,
) -> (Check<'s, Admission<'s, T>>, Result<(), Refused>) {
    let world = World::new(Admitting {
        check,
        block,
        walked: None,
    });
    {
        let language = NothingIn::new().rule(admit_block);
        let mut machine = Machine::conduct(language, &world, &[asked(AdmitBlock)]);
        assert_eq!(
            machine.run(u64::MAX),
            Ending::Done,
            "the machine runs until nothing moves"
        );
    }
    let admitting = world.into_inner();
    (
        admitting.check,
        admitting.walked.expect("the rule of the block ran"),
    )
}
