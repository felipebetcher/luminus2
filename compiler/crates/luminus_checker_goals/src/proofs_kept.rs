//! The proofs the driver wrote at holes, kept by the shape of their goal
//! and given to a later hole of the same goal (`driver.rs`, `run`): a
//! goal a hole proved is a fact of the scope from there on, as a
//! hypothesis is, and a hole of it asks no decider again.
//!
//! **One probe, by the shape of the goal.** A goal is kept under the
//! number of its shape among the shapes conversion keeps
//! (`luminus_values`, `shape.rs`): two values of one shape are one value
//! up to conversion, so a later goal of the same shape is the same
//! proposition, found by one lookup of its number. No fact proved in
//! scope is walked and none is compared by conversion. A goal of another
//! shape that converts with one kept is decided again: the table saves
//! work, and never changes an answer.
//!
//! **What a proof depended on takes it back, no more and no less.** A
//! proof depends on the locals its search read and on the refinements
//! its reading read. The refinement is kept with it, the deepest the
//! reading read (`Check::read_under`), and the proof is read only where
//! that one is in force: one that read none is read everywhere, and one
//! that read a refinement no longer in force is not kept at all. The
//! locals are those of the scope of the hole, where the search read its
//! hypotheses, and the term written does not show them all: a hypothesis
//! bound to a value is read through it, so the proof from `low =
//! below(n)` names `below(n)` and not `low`. So the binders of the
//! hole's scope are kept with it (`ScopeEntered`), and the proof is read
//! only where they still begin the scope of the later hole
//! (`scope_begins_with`), one lookup: a block that ends takes its
//! binders and every fact proved from them, as it takes a hypothesis. A
//! proof under some hypotheses is one under more, so nothing else of the
//! scope takes it back. Where it is given, it is written at the new hole
//! as any decided term is, and the rules check it against the hole's
//! type where the hole stands (`Writing::solve_proof`): what they
//! refuse is decided as if nothing were kept.
//!
//! An attempt given up takes back what it kept (`SearchKept::mark`), as
//! it takes back the shapes it numbered. The table lasts the check, as
//! the shapes do.
//!
//! Time: O(1) to keep, to look up and, for each proof an attempt takes
//! back, to drop. Space: one entry for each hole proved and kept.

use luminus_checker_asking::unify::ScopeEntered;
use luminus_rules::{Refinement, Value};
use luminus_structures::Map;

/// The proofs kept, in the order kept, and the latest of each shape.
#[derive(Default)]
pub(crate) struct ProofsKept {
    proofs: Vec<KeptProof>,
    /// The place of the latest proof of each shape in `proofs`.
    // tidy(table): no answer: the places of `proofs` by their shape, cut back with them
    latest: Map<u32, usize>,
}

/// A proof written at a hole of a goal of the shape `shape`.
struct KeptProof {
    shape: u32,
    proof: Value,
    /// The deepest refinement the reading of the proof read, none where
    /// it read none.
    under: Option<Refinement>,
    /// The binders of the scope of the hole it was written at.
    scope: ScopeEntered,
    /// The place of the proof of the same shape before it, which it
    /// hides until an attempt takes it back.
    hides: Option<usize>,
}

impl ProofsKept {
    /// How many proofs are kept, which an attempt comes back to.
    pub(crate) fn len(&self) -> usize {
        self.proofs.len()
    }

    /// The proofs kept since an attempt began dropped, as it is given up.
    pub(crate) fn truncate(&mut self, len: usize) {
        while self.proofs.len() > len {
            let Some(dropped) = self.proofs.pop() else {
                return;
            };
            match dropped.hides {
                Some(place) => {
                    self.latest.insert(dropped.shape, place);
                }
                None => {
                    self.latest.remove(&dropped.shape);
                }
            }
        }
    }

    /// Keeps the proof of a goal of the shape `shape`, written at a hole
    /// of the scope `scope`, which read no refinement deeper than
    /// `under`.
    pub(crate) fn keep(
        &mut self,
        shape: u32,
        proof: Value,
        under: Option<Refinement>,
        scope: ScopeEntered,
    ) {
        let hides = self.latest.insert(shape, self.proofs.len());
        self.proofs.push(KeptProof {
            shape,
            proof,
            under,
            scope,
            hides,
        });
    }

    /// The latest proof kept of a goal of the shape `shape`, with the
    /// refinement it read under and the scope of its hole.
    pub(crate) fn of_shape(&self, shape: u32) -> Option<(Value, Option<Refinement>, ScopeEntered)> {
        let kept = self.proofs.get(*self.latest.get(&shape)?)?;
        Some((kept.proof, kept.under, kept.scope))
    }
}
