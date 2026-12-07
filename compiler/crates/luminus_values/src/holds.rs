//! What a definition holds below a path that may not end, read from
//! what its block states (`luminus_terms::Holds`): a definition whose
//! whole value is held may not end, and never unfolds (`not_ending`).
//! The rules log and check what a body holds (`luminus_rules`,
//! `holds.rs`); this is the reading evaluation needs.
//!
//! The paths a definition holds are a regular set written as a grammar
//! whose words are fields, as the access graphs of Khedker, Sanyal and
//! Karkare ("Heap reference analysis using access graphs", TOPLAS 2007)
//! write the unbounded paths a heap is reached by.
//!
//! Time: a question walks the places of the definitions it reaches once
//! for each suffix of the path, O(places × path); a definition that
//! holds nothing answers in O(1). Space: the places walked.

use luminus_structures::{Map, Set};
use luminus_terms::{Holds, Member, Read, TermBuilder};

use crate::evaluate::State;
use crate::value::Global;

/// What a value holds below a path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Below {
    Nothing,
    /// Something strictly below it, and not all of it.
    Under,
    /// All of it: a prefix of the path holds what may not end.
    Whole,
}

/// The places of the definitions of the block in work not stated yet,
/// that a question reads in place of none.
pub type Candidates = Map<Member, Vec<Holds>>;

impl<'s> State<'s> {
    /// What a definition holds below `path`, reading the places of the
    /// block in work not stated yet from `candidates`. One stack of
    /// questions, each a definition, a path and whether only something
    /// at all is asked; a question met again adds nothing.
    // tidy(ends): each question once, by `seen`; a path grows only toward a block frozen before,
    // and blocks have no cycle
    pub fn below(
        &mut self,
        work: &TermBuilder<'s>,
        (global, path): (Global, &[u32]),
        candidates: &Candidates,
    ) -> Below {
        let mut found = Below::Nothing;
        let mut seen: Set<(u32, Member, Vec<u32>, bool)> = Set::default();
        let mut questions = vec![(global, path.to_vec(), false)];
        while let Some((global, path, any)) = questions.pop() {
            if !seen.insert((global.source.0, global.member, path.clone(), any)) {
                continue;
            }
            let (places, closed) = match self.block_of(global) {
                None => match work.termination(global.member) {
                    Some(termination) => (termination.holds.to_vec(), Some(termination.closed)),
                    None => (
                        candidates.get(&global.member).cloned().unwrap_or_default(),
                        None,
                    ),
                },
                Some(block) => match block.termination(global.member) {
                    Some(termination) => (termination.holds.to_vec(), Some(termination.closed)),
                    None => (Vec::new(), None),
                },
            };
            for place in places {
                let shared = place.at.len().min(path.len());
                if place.at[..shared] != path[..shared] {
                    continue;
                }
                let covers = place.at.len() <= path.len();
                match place.through {
                    None if covers && !any => return Below::Whole,
                    None => found = found.max(Below::Under),
                    Some((target, from)) => {
                        let next = self.resolve_in(work, global.source, target);
                        // A path that grows names a definition whose
                        // cycle was whole before; one that does not is
                        // read as holding all, which only refuses.
                        if !from.is_empty() && covers && next.source == global.source {
                            let earlier = match self.block_of(next) {
                                None => work.termination(next.member),
                                Some(block) => block.termination(next.member),
                            }
                            .map(|termination| termination.closed);
                            if earlier.is_none() || closed.is_none() || earlier >= closed {
                                if any {
                                    found = found.max(Below::Under);
                                    continue;
                                }
                                return Below::Whole;
                            }
                        }
                        match covers {
                            true => {
                                let mut asked = from.to_vec();
                                asked.extend_from_slice(&path[place.at.len()..]);
                                questions.push((next, asked, any));
                            }
                            false => questions.push((next, from.to_vec(), true)),
                        }
                    }
                }
            }
        }
        found
    }

    /// Whether a definition may not end: its whole value holds what may
    /// not end. Such a definition never unfolds.
    #[inline]
    pub(crate) fn not_ending(&mut self, work: &TermBuilder<'s>, global: Global) -> bool {
        self.below(work, (global, &[]), &Candidates::default()) == Below::Whole
    }
}
