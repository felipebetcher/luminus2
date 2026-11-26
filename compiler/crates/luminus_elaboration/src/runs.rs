//! Where the run of each kind of action the core performs stands in the
//! source (`luminus_rules::Placed`): the place a fault and a stuck space
//! are reported at, and a choice is taken in. A place is read off what
//! the action holds and never off who posted it
//! (`scratchpad/kernel-on-machine/engine.md`, section 4). The engine
//! compares places, and two choices at one place by their structure; the
//! language writes no order.
//!
//! - The node an action stands for or was made at, read off its node
//!   (`Elaborate`, an item of the table) or off the hole it decides
//!   (`Give`, a kind found, a token found, a goal decided, a hypothesis
//!   taken), each hole by what its maker said it is; a default at the hole
//!   its term is; a pair to unify at the node the question that compared
//!   it stands for, else, as what a branch taught, at the first in the
//!   source of the holes at its heads.
//! - An action that names no node (a member's work) stands nowhere
//!   (`#[derive(PlacedNowhere)]`, beside its type), and after every one
//!   that does.
//!
//! A place reads the action, the world and what makers said; never
//! whether a hole is told.
//!
//! Time: O(1) for each place, a hole's O(how many holes it was made
//! through).

use luminus_checker::{KindSiteDescribed, Unify};
use luminus_rules::{Description, Descriptions, Hole, Name, Place, Placed};
use luminus_terms::{Form, SourcePlace, Term};

use crate::Elaborating;
use crate::decided::{Decide, NotProved};
use crate::forms::AsWritten;
use crate::forms::entries::Defaulted;
use crate::forms::functions::FindKind;
use crate::forms::roles::{LiteralType, OwnType};
use crate::holes::{Elaborate, Give, Say, SayValue};
use crate::hypothesis::FromHypothesis;
use crate::table::FromTable;
use crate::tokens::{FromFacts, FromTokens, TokenAsked};
use crate::unify::Taught;

/// A place of the source as the engine compares it: the statement, then
/// the node. No run of the core stands inside a node, so `within` is 0.
pub(crate) fn place(source: SourcePlace) -> Place {
    Place {
        statement: source.statement,
        node: source.node,
        within: 0,
    }
}

/// A kind site stands at the function type it is the kind of.
impl<'b> Description<Elaborating<'b>> for KindSiteDescribed {
    type Made = Name;
    fn place(self, world: &Elaborating<'b>) -> Option<Place> {
        Some(place(world.world.kind_sites_made.get(self.0).place))
    }
}

impl<'b> Placed<Elaborating<'b>> for Elaborate {
    fn place(self, world: &Elaborating<'b>, _: Descriptions<'_>) -> Option<Place> {
        Some(place(world.elaborated_place(self)))
    }
}

impl<'b> Placed<Elaborating<'b>> for FromTable {
    fn place(self, world: &Elaborating<'b>, _: Descriptions<'_>) -> Option<Place> {
        let (statement, node, _) = &world.table_items.get(self.0).at;
        Some(place(crate::holes::place_of(*statement, *node)))
    }
}

impl<'b> Placed<Elaborating<'b>> for Give {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.givings.get(self.0).0.hole(), descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for SayValue {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.sayings.get(self.0).hole, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for Say {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.sayings.get(self.0).hole, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for FindKind {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.kinds.get(self.0).2.hole(), descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for Decide {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.requests.get(self.0).hole, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for NotProved {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.unproved.get(self.0).hole, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for TokenAsked {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.requests.get(self.0).hole, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for FromFacts {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.requests.get(self.0).hole, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for FromTokens {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.requests.get(self.0).hole, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for FromHypothesis {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(self.0, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for Defaulted {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        let arguments = &world.defaults.get(self.0).arguments;
        world.term_place(*arguments.last()?, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for AsWritten {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.meetings.get(self.0).hole.hole(), descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for LiteralType {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.term_place(world.term_defaults.get(self.0).term, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for OwnType {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.term_place(world.term_defaults.get(self.0).term, descriptions)
    }
}

impl<'b> Placed<Elaborating<'b>> for Unify {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        match world.world.unify_node(self) {
            Some(node) => Some(place(node)),
            None => world.first_place(crate::rename::heads_as_met(self, world), descriptions),
        }
    }
}

impl<'b> Placed<Elaborating<'b>> for Taught {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.first_place(crate::rename::heads_as_met(self.0, world), descriptions)
    }
}

impl Elaborating<'_> {
    /// Where `hole` stands: where its maker made it, by what it said.
    pub(crate) fn hole_place(&self, hole: Hole, descriptions: Descriptions<'_>) -> Option<Place> {
        self.described_in(hole, descriptions)?.at
    }

    /// Where the hole a term is stands; none for a term that is no hole.
    /// The hole `term` is, where it is one: what a choice about the term
    /// is for (`Choice::hole`).
    pub(crate) fn term_hole(&self, term: Term) -> Option<Hole> {
        match self.world.growing().form(term) {
            Form::Unknown { unknown, .. } => Some(unknown),
            _ => None,
        }
    }

    pub(crate) fn term_place(&self, term: Term, descriptions: Descriptions<'_>) -> Option<Place> {
        match self.world.growing().form(term) {
            Form::Unknown { unknown, .. } => self.hole_place(unknown, descriptions),
            _ => None,
        }
    }

    /// Of the places `holes` stand at, the first in the source.
    fn first_place(
        &self,
        holes: [Option<Hole>; 2],
        descriptions: Descriptions<'_>,
    ) -> Option<Place> {
        holes
            .into_iter()
            .flatten()
            .filter_map(|hole| self.hole_place(hole, descriptions))
            .min()
    }
}
