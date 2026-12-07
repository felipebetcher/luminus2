//! **Read back.** Where the `match` is on a variable, a part its ends
//! leave different is the `match` of the variable over what each end
//! leaves, written once the ends are walked (`read_back`): each end knows
//! the constructor of the variable there, and a later `match` on it reads
//! the part back, since the variable is that constructor in each branch.
//! A part that names a field a branch binds, or two ends of one
//! constructor that leave it different, or a branch of the default, keep
//! it an erased field, as on any other scrutinee.
//!
//! Time: O(the ends) for each part read back.

use crate::meetings::crossing::names_inside;
use crate::meetings::meeting::{Change, Opening};
use crate::meetings::opened::{opened_at, opened_type};
use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::{Reading as _, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_unification::view::HoldsAsking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::Value;

/// Where the `match` at `node`, whose ends meet, is on a variable: the
/// variable, by which a part its ends leave different is read back
/// (`read_back`). A `match` that ends another part's ends tells nothing.
pub(crate) fn over(check: &mut Walking<'_>, node: Node, variable: luminus_rules::Local) {
    let Some(ends) = crate::writes::ends_at(check, node) else {
        return;
    };
    let Some(meeting) = check.frames.get::<crate::writes::Ends>(ends).meeting() else {
        return;
    };
    let at = &check.meetings[meeting];
    if at.node == node && at.over.is_none() && at.ends.is_empty() {
        check.meetings.change(meeting, |at| {
            at.over = Some((variable, Vec::new()));
            ((), Change::Over)
        });
    }
}

/// The number of the constructor the variable a meeting is over is where
/// the walk stands, where the branches around it say.
pub(super) fn constructor_here(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    meetings: &mut crate::meetings::meeting::Meetings<'_>,
    meeting: usize,
) -> Stopping<Option<luminus_rules::terms::ConstructorNumber>> {
    let Some((variable, _)) = meetings[meeting].over.as_ref().map(|(v, e)| (*v, e.len())) else {
        return Ok(None);
    };
    let type_ = check.checker.rules.local_type(variable);
    let Some((former, _)) = luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let Some((constructor, _)) = luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        Value::local(variable),
    )?
    else {
        return Ok(None);
    };
    Ok(check
        .checker
        .members
        .constructors(former.block, former.member)
        .and_then(|constructors| {
            luminus_rules::terms::ConstructorNumber::each(constructors.len())
                .zip(constructors)
                .find(|(_, one)| one.member == constructor.member)
        })
        .map(|(number, _)| number))
}

/// A part the ends of a `match` on a variable leave different, as the
/// `match` of the variable over what each end leaves
/// (`language/syntax.md`, `match`, Tokens): each end knows the
/// constructor of the variable, the ends of one constructor leave one
/// value, which names nothing the branch binds, and every constructor
/// that fits has an end. A later `match` on the variable reads it back,
/// since the variable is that constructor in each branch. None where
/// any of this fails: the part is then an erased value with no name.
/// Time: one comparison for each end, and the `match` written.
// tidy(decides converts_with_parts_open): a part read back over a variable where every end agrees
pub(super) fn read_back(
    check: &mut Walking<'_>,
    (node, meeting): (Node, usize),
    (at, path): &(usize, Opening),
) -> Stopping<Option<Value>> {
    let Some((variable, on)) = check.meetings[meeting].over.clone() else {
        return Ok(None);
    };
    let depth = check.meetings[meeting].depth;
    let mut values: Vec<(luminus_rules::terms::ConstructorNumber, Value)> = Vec::new();
    for (end, number) in on.iter().enumerate() {
        if check.meetings[meeting].ends[end].answers().is_none() {
            continue;
        }
        let Some(number) = *number else {
            return Ok(None);
        };
        let value = opened_at(check, meeting, end, (*at, path))?;
        if names_inside(&mut check.checker, value, depth)? {
            return Ok(None);
        }
        match values.iter().find(|(one, _)| *one == number) {
            Some(&(_, other)) => {
                if !check.asking().converts_with_parts_open(value, other)? {
                    return Ok(None);
                }
            }
            None => values.push((number, value)),
        }
    }
    let Some(type_) = opened_type(check, meeting, (*at, path))? else {
        return Ok(None);
    };
    if names_inside(&mut check.checker, type_, depth)? {
        return Ok(None);
    }
    let of = check.checker.rules.local_type(variable);
    let count = match luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        of,
    )? {
        Some((former, _)) => check
            .checker
            .members
            .constructors(former.block, former.member)
            .map_or(0, <[_]>::len),
        _ => return Ok(None),
    };
    let environment = check.checker.rules.writer().environment_now();
    let mut branches = Vec::with_capacity(count);
    for number in luminus_rules::terms::ConstructorNumber::each(count) {
        let asked = (of, Value::local(variable), number, environment);
        let Some(bound) = luminus_rules::Typing::probing(check, asked, |check, probe| {
            luminus_checker_goals::case_readers::case_bound(&mut check.asking(), probe)
        })?
        else {
            continue;
        };
        let Some(&(_, value)) = values.iter().find(|(one, _)| *one == number) else {
            return Ok(None);
        };
        let Some(bound) = bound? else {
            return Ok(None);
        };
        branches.push(luminus_rules::ProofCase {
            number,
            fields: bound.fields,
            hypotheses: bound.hypotheses,
            steps: Vec::new(),
            result: luminus_rules::ProofPart::Value(value),
        });
    }
    let typed = check.checker.rules.writing().written_typed(type_)?;
    let expected = check.typing().as_expected(&typed)?;
    let (_, hole) = luminus_checker_unification::unify::unknown_at(
        check.checker(),
        expected,
        at_node(node),
        luminus_checker_state::unknowns::Purpose::Made,
    )?;
    let hole = check.typing().value(&hole)?;
    let Some(unknown) = check.checker.rules.converting().waits_on(hole)? else {
        return Ok(None);
    };
    let cases = luminus_rules::ProofPart::Cases {
        scrutinee: variable,
        motive: Box::new(luminus_rules::ProofPart::Value(type_)),
        branches,
        over: None,
    };
    // The value, not the unknown: written in a branch where the variable
    // is that constructor, it is written for it (`luminus_rules_typing`,
    // `quote.rs`, `case_over_variable`).
    match check
        .checker
        .rules
        .writing()
        .solve_proof(unknown, &[], &[], &cases)?
        .refused_as_none()?
    {
        Some(()) => Ok(Some(check.checker.rules.converting().force(hole)?)),
        None => Ok(None),
    }
}
