//! The admission of a block, conducted on the machine (`luminus_machine`):
//! the block is the question the conductor asks, and the rules that check
//! it are the machine's rules.
//!
//! What the rules share is what does not change while the block is
//! checked (the block, what it states, how it is read, who searches its
//! ranks) and the arena the rule of the block puts its walk in. The walk's
//! own state, the check and the search for ranks, is the rule's: made by
//! it and held by no other.
//!
//! The rules move onto the machine from the top of the walk down
//! (`scratchpad/kernel-on-machine/`): the rule of the block walks its
//! members as the kernel did, inside one step.
//!
//! Time: what the walk costs, and a step of the machine.

use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Arena, Datum, Descriptions, Kept, NothingIn, Place, Placed, Refusal, Rules as _, Runs, posed,
    refusal, waits,
};
use luminus_terms::Block;

use crate::oracle::admit::{Kernel, MakeReading, Stated, Walk};
use crate::oracle::facts::SearchesRanks;
use crate::rules::run::Limits;

/// The block in work, as the conductor asks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct AdmitBlock;

impl luminus_rules::Question for AdmitBlock {
    type Answer = ();
}

/// The block is about no one node: its rule stands at no place.
impl<M: MakeReading> Placed<Admitting<'_, M>> for AdmitBlock {
    fn place(self, _: &Admitting<'_, M>, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}

/// Why the rule of the block was refused.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
enum Refused {
    /// Its run spent its fuel.
    Spent,
}

/// What the rules of an admission share.
struct Admitting<'b, M: MakeReading> {
    block: &'b Block,
    stated: &'b Stated,
    reading: M,
    limits: Limits,
    ranks: &'b dyn SearchesRanks,
    /// Where the rule of the block puts its walk.
    walks: Arena<Walk<M::Answers>>,
    /// Where the runs of the rules keep what they freeze.
    kept: Kept,
}

impl<M: MakeReading> Runs for Admitting<'_, M> {
    type State = ();
    fn kept(&self) -> &Kept {
        &self.kept
    }
    fn starting(&self) {}
    fn spent(&self, (): ()) -> Refusal {
        refusal(Refused::Spent)
    }
}

/// The rule of the block: its members walked, by a check and a search of
/// its own.
#[waits]
fn admit_block<'w, 'b, M: MakeReading>(
    _: AdmitBlock,
    world: &'w Admitting<'b, M>,
) -> Result<(), Refusal> {
    world.walks.push(Kernel::walk_block(
        world.block,
        world.stated,
        world.reading,
        world.limits,
        world.ranks.search(),
    ));
    Ok(())
}

/// The members of `block` walked on the machine.
pub(crate) fn walk<M: MakeReading>(
    block: &Block,
    stated: &Stated,
    reading: M,
    limits: Limits,
    ranks: &dyn SearchesRanks,
) -> Walk<M::Answers> {
    let world = Admitting {
        block,
        stated,
        reading,
        limits,
        ranks,
        walks: Arena::new(),
        kept: Kept::new(),
    };
    {
        let language = NothingIn::new().answer(admit_block);
        let mut machine = Machine::conduct(language, &world, &[posed(AdmitBlock)]);
        assert_eq!(
            machine.run(u64::MAX),
            Ending::Done,
            "the machine runs until nothing moves"
        );
    }
    let mut walks = world.walks.into_values();
    assert_eq!(walks.len(), 1, "the rule of the block walks it once");
    walks.pop().expect("the rule of the block put its walk")
}
