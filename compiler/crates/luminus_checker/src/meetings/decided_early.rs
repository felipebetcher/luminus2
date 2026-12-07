//! A rule that reads the result before the ends are walked (a `cast`
//! written for a proof, `casts.rs`, `transport`; a proof or a class
//! of a quotient taken apart; a motive refined for a scrutinee; a join
//! point of shared rows; a statement that takes a value apart) decides the
//! meeting first, with nothing crossing (`decided_before`). A call of a
//! loop that comes back decides the meeting of the loop's exits over the
//! ends walked before it (`decided_where_read`); each end after it answers
//! what crosses and gives its tuple at once, at the result decided.
//!
//! Time: O(1) beside deciding the meeting with what was walked.

use crate::meetings::decision::decide;
use crate::meetings::meeting::Change;
use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsWriting;
use luminus_rules::Value;

/// Where a part must know its result before its ends are walked, as a
/// `match` written as a `cast` does (`casts.rs`, `transport`): the
/// meeting of the part in work it ends, where no end walked yet fixed
/// that a token crosses, is decided with nothing crossing, and its ends
/// give what any part's do.
pub(crate) fn decided_before(
    check: &mut Walking<'_>,
    node: Node,
    ends: Option<usize>,
) -> Stopping<()> {
    let Some(ends) = ends else {
        return Ok(());
    };
    let Some(meeting) = check.frames.get::<crate::writes::Ends>(ends).meeting() else {
        return Ok(());
    };
    decided_first(check, node, meeting)
}

/// A meeting whose join point takes no value used once: a call of it
/// reads whether it gives one from its result, and nothing crosses, so
/// the meeting is decided before the body of the join point
/// (`join_point.rs`, `join_point`; `rows.rs`, a body several leaves take).
/// `join` is the type of the join point.
// tidy(waits stop_waits): a join point whose class waits is read as one that carries nothing used
// once, as before it was read: what a call of it gives is read where it stands
pub(crate) fn decided_unless_carried(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
    join: Value,
) -> Stopping<()> {
    // A join point whose class waits is read as one that carries nothing
    // used once: what a call of it gives is read where it stands.
    match check
        .checker
        .rules
        .converting()
        .takes_or_gives_used_once(join)
        .refused_as_none()
    {
        Ok(Some(true)) => Ok(()),
        Ok(Some(false) | None) | Err(Stop::Waits(_)) => decided_first(check, node, meeting),
        Err(stop) => Err(stop),
    }
}

/// A meeting read where a call that comes back stands, before every end
/// is walked (`jumps.rs`, `comes_back`): what the call gives is read
/// where it stands, so the meeting is decided over the ends walked so
/// far, as for a step that cannot wait, and each end walked after gives
/// its value or its tuple at the result decided (`decided_asked`). Where
/// no end fell through yet, nothing crosses. The answer is whether the
/// result is a tuple.
pub(crate) fn decided_where_read(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
) -> Stopping<bool> {
    check.meetings.change(meeting, |at| {
        (
            (),
            Change::ReadEarly(std::mem::replace(&mut at.read_early, true)),
        )
    });
    if check.meetings[meeting].crossing.is_none() {
        decided_first(check, node, meeting)?;
    }
    decide(check, node, meeting)
}

/// A meeting decided before its ends, with nothing crossing, where no end
/// walked yet fixed that a token crosses.
fn decided_first(check: &mut Walking<'_>, node: Node, meeting: usize) -> Stopping<()> {
    // Where an end walked already fixed that tokens cross, what opens is
    // known only once every end is: it waits. Where it fixed that none
    // does, the result is what it will be.
    let at = &check.meetings[meeting];
    if at.decided.is_some()
        || at
            .crossing
            .as_ref()
            .is_some_and(|crossing| !crossing.is_empty())
    {
        return Ok(());
    }
    check.meetings.change(meeting, |at| {
        ((), Change::Crossing(at.crossing.replace(Vec::new())))
    });
    decide(check, node, meeting).map(|_| ())
}

/// Where the rows read the type expected of a `match`, or of a binding
/// by a pattern, for a scrutinee that is no variable (`rows.rs`): the
/// meeting of the part in work `ends`, which the `match` or the block of
/// the binding ends, at `node`, is decided first where its value names
/// the scrutinee, so that the type read is the one its branches give.
// tidy(waits stop_waits): the type expected is read for the scrutinee as written where the `match`
// is read (`language/syntax.md`, Refinement: its occurrences in the expected type, as written, are
// read as the constructor): what is not known yet holds no occurrence of it
pub(crate) fn decided_if_read(
    check: &mut Walking<'_>,
    (node, ends): (Node, Option<usize>),
    scrutinee: Value,
) -> Stopping<()> {
    let Some(ends) = ends else {
        return Ok(());
    };
    let Some(meeting) = check.frames.get::<crate::writes::Ends>(ends).meeting() else {
        return Ok(());
    };
    let value = check.meetings[meeting].value.type_();
    // The type expected is read for the scrutinee as written where the
    // `match` is read (`language/syntax.md`, Refinement): what is not
    // known yet holds no occurrence of it.
    match check
        .checker
        .rules
        .writing()
        .occurs_in(value, scrutinee)
        .refused_as_none()
    {
        Ok(Some(true)) => {
            check.meetings.change(meeting, |at| {
                (
                    (),
                    Change::Abstracted(std::mem::replace(&mut at.abstracted, true)),
                )
            });
            decided_before(check, node, Some(ends))
        }
        Ok(Some(false) | None) | Err(Stop::Waits(_)) => Ok(()),
        Err(stop) => Err(stop),
    }
}
