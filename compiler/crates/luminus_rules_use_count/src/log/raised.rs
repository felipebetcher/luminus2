//! What stood raised where a part walked later stood (`RaisedStood`),
//! and the statements written in front in work (`InFront`): a walk taken
//! up stands where its mark stood for the calls not bound, as it does in
//! its record, and a mark made in a statement written in front stands
//! where its statement began (`CountKept::raised_stood`).
//!
//! Time: the ranges a part walked now leaves out, O(f log f) in the
//! statements in front in work f. Space: the members not decided yet the
//! calls not bound lean on, for each part walked later.

use luminus_rules_block_in_work::entries::Leaned;

/// What the statement a part walked later stood in had raised there: the
/// calls that are no term typed and not bound, and the members not
/// decided yet they lean on (`CountKept::raised_stood`). The walk taken
/// up stands there again for them, as it does in the bodies and under
/// the refinement it stood in: what a later statement raised is not read
/// by the subjects of the statement the walk stood in, and what the walk
/// raises is told to that statement alone, by what it gave (`WalkGave`).
#[derive(Clone, Debug)]
pub struct RaisedStood {
    pub(super) new_values: u32,
    pub(super) undecided: Vec<Leaned>,
}

/// A statement bound in front in work (`CountKept::front_begins`). It
/// stands where its statement began: the positions entered between the
/// two events are set aside while it is written, and a part walked later
/// in it stands, for the calls not bound, where its statement began,
/// with what the statement in front raised since (`raised_stood`).
#[derive(Clone, Copy, Debug)]
pub(super) struct InFront {
    /// The event its statement began at.
    pub(super) began: u32,
    /// Its own `Event::Front`.
    pub(super) front: u32,
    /// How many calls not bound and members they lean on stood where its
    /// statement began.
    pub(super) beginning: (u32, u32),
    /// How many stood where the statement in front began.
    pub(super) at_front: (u32, u32),
}

/// The ranges of what was raised that stand after where a part walked now
/// stands: for each statement in front in work, what its statement in
/// work raised between where it began and where the statement in front
/// began, `ranges`, cut at `length`, what stands raised now. They are
/// given in order and apart. O(r log r) in the ranges r.
pub(super) fn placed_after(
    ranges: impl Iterator<Item = (u32, u32)>,
    length: u32,
) -> impl Iterator<Item = (u32, u32)> {
    let mut ranges: Vec<(u32, u32)> = ranges
        .map(|(from, to)| (from.min(length), to.min(length)))
        .filter(|(from, to)| from < to)
        .collect();
    ranges.sort_unstable();
    let mut joined: Vec<(u32, u32)> = Vec::with_capacity(ranges.len());
    for (from, to) in ranges {
        match joined.last_mut() {
            Some(last) if from <= last.1 => last.1 = last.1.max(to),
            _ => joined.push((from, to)),
        }
    }
    joined.into_iter()
}
