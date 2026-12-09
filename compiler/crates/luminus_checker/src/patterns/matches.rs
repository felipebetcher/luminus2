//! A `match`, and a binding by a pattern: its scrutinee walked, whose
//! pattern is the first row, and its rows once the type they read is
//! known (`rows.rs`).
//!
//! A `match` whose scrutinee is fields of records from a variable with no
//! value opens each record on the way in front of its statement and is the
//! `match` on the last name, so a path is refined as it stands
//! (`refined_path`; `language/syntax.md`, Refinement).
//!
//! A `match` checked against a binder not fixed yet waits for it, and one
//! whose statement ends with it open takes it as its motive
//! (`match_checked`).
//!
//! Time: the walk of the scrutinee and of the rows, beside one statement
//! in front for each record a refined path opens.

use crate::meetings::meeting::Begins;
use crate::patterns::casts::transport;
use crate::statement_end::ends::Settled;
use crate::walk::entries::infer;
use crate::walk::root::Walking;
use crate::walk::root::lend;
use crate::walk::steps::{Step, postpone};
use luminus_abstract_syntax::{Children, Node};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::printer::field_signs;
use luminus_checker_state::checker::{Reading as _, Stop, Stopping, node as at_node};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::{Expected, Fresh, Typed, Value};

/// A `match` checked against the type expected of it. Where the head of
/// that type is an unknown of the source, a binder a call leaves out, the
/// `match` waits for it, kept with nothing walked, and is entered again
/// from its start once the unknown has a value (`language/syntax.md`,
/// Refinement): its motive is that type. Where its statement ends with
/// the unknown still open, that unknown is its motive (`steps.rs`,
/// `Choice::Motive`). An unknown the checker made where the source gives
/// no type, the value of a loop or what the ends of a `match` give, is
/// the motive at once, as where none is given (The motive). O(1) beside
/// `match_against`.
pub(crate) fn match_checked<'s>(
    check: &mut Walking<'s>,
    node: Node,
    written: (Node, Children<'s>),
    expected: Expected,
) -> Stopping<Typed> {
    if let Some(on) = check
        .checker
        .rules
        .converting()
        .waits_on(expected.type_())?
        && let Some(entry) = luminus_checker_state::checker::unknowns(&mut check.checker).get(on)
        && let luminus_checker_state::unknowns::Purpose::Binder { .. } = entry.role
    {
        let step = Step::Check { node, expected };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    match_against(check, node, written, expected)
}

/// A `match` whose motive is `motive` as it stands, an unknown too: an
/// inferred `match`, or one whose statement ended with the type expected
/// of it open. Where its ends write or meet, it is a part bound in front
/// (`writes.rs`, `writing_part`), which asks the type its rows are
/// checked against.
pub(crate) fn match_against<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (scrutinee, branches): (Node, Children<'s>),
    motive: Expected,
) -> Stopping<Typed> {
    let writes = crate::writes::writing_part(
        check,
        node,
        (Some(motive), Some(Begins::WhereTheRowsTake)),
        |check| {
            let walked = scrutinee_of_match(check, scrutinee, branches)?;
            split_postponed(check, node, (scrutinee, branches), walked, motive)
        },
        |check, walked, asked| match_on(check, node, scrutinee, branches, walked, asked),
    )?;
    if let Some(typed) = writes {
        return Ok(typed);
    }
    // The rule of a `match` over the branches of the source: the motive is
    // the type expected, whatever the scrutinee.
    let walked = scrutinee_of_match(check, scrutinee, branches)?;
    match_on(check, node, scrutinee, branches, walked, motive)
}

/// A `match` whose ends write or meet, once its scrutinee is walked:
/// where its split waits, for the end of its statement as an unknown
/// that only the last step of unification fixes, the part waits whole,
/// and so does its meeting (`language/syntax.md`, Where paths meet, What
/// waits): nothing of it begins, and it is taken up from its scrutinee
/// walked, as the part bound in front (`part_taken_up`). Else the part
/// goes on with the scrutinee. O(1) beside the split's reading.
fn split_postponed<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (scrutinee, branches): (Node, Children<'s>),
    walked: Settled<Scrutinee>,
    motive: Expected,
) -> Stopping<std::ops::ControlFlow<Typed, Settled<Scrutinee>>> {
    let rows = crate::patterns::rows::branches(check.checker.here.statement(), branches);
    let (typed, value) = walked.get();
    let (scrutinee_type, scrutinee_value) = (typed.type_(), *value);
    let Some(on) = crate::patterns::tree::split_waits(
        &mut check.asking(),
        scrutinee_type,
        scrutinee_value,
        &rows,
        None,
    )?
    else {
        return Ok(std::ops::ControlFlow::Continue(walked));
    };
    let step = Step::Match {
        node,
        scrutinee,
        branches,
        value: walked,
        expected: motive,
        part: true,
    };
    let placeholder = postpone(check, step, Some(motive), on, at_node(node))?;
    Ok(std::ops::ControlFlow::Break(placeholder))
}

/// A `match` whose split waited before its ends wrote or met, taken up:
/// the part bound in front, from its scrutinee walked (`split_postponed`),
/// which waits again where the split still does.
pub(crate) fn part_taken_up<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (scrutinee, branches): (Node, Children<'s>),
    walked: Settled<Scrutinee>,
    motive: Expected,
) -> Stopping<Typed> {
    let mut kept = Some(walked);
    let writes = crate::writes::writing_part(
        check,
        node,
        (Some(motive), Some(Begins::WhereTheRowsTake)),
        |check| {
            let walked = kept.take().ok_or(luminus_rules::Wrong::malformed())?;
            split_postponed(check, node, (scrutinee, branches), walked, motive)
        },
        |check, walked, asked| match_on(check, node, scrutinee, branches, walked, asked),
    )?;
    match (writes, kept) {
        (Some(typed), _) => Ok(typed),
        (None, Some(walked)) => match_on(check, node, scrutinee, branches, walked, motive),
        (None, None) => Err(luminus_rules::Wrong::malformed().into()),
    }
}

/// The scrutinee of a `match` walked, with the pattern of its first
/// branch as the first row (`scrutinee_walked`).
pub(crate) fn scrutinee_of_match<'s>(
    check: &mut Walking<'s>,
    scrutinee: Node,
    branches: Children<'s>,
) -> Stopping<Settled<Scrutinee>> {
    let first = branches
        .clone()
        .find_map(|branch| check.checker.here.statement().branch(branch))
        .map(|branch| branch.pattern);
    scrutinee_walked(check, scrutinee, first)
}

/// The walk of the scrutinee of a `match`, or of the value of a binding
/// by a pattern, whose pattern is the first row (`language/syntax.md`,
/// Patterns in a binding). A scrutinee that is fields of records from a
/// variable is the nested pattern on the variable: each record on the
/// way is opened in front, and the rows are on the name of the field.
/// The rows decide where the scrutinee stands: a split looks at it, a
/// name binds it, and the default branch is given it back. So it is
/// walked apart, and its uses count where the rows take it; one that
/// gives a new value is bound first. The scrutinee is a statement of its
/// own (`language/syntax.md`, `match`, The scrutinee): what its statement
/// fixes where it ends is fixed before the rows take it apart, the
/// requests that wait for that end, the defaults, and a lambda that
/// waited for its statement with its environment (Lambdas). So the rows
/// of a `match` read the value as the rest of a binding does: what they
/// take is `Settled`. The answer is the scrutinee named, and its value.
pub(crate) fn scrutinee_walked<'s>(
    check: &mut Walking<'s>,
    scrutinee: Node,
    first: Option<Node>,
) -> Stopping<Settled<Scrutinee>> {
    let begins = luminus_checker_state::events::Event::Begins;
    luminus_checker_state::checker::happened(&mut check.checker, scrutinee, begins);
    let path = refined_path(&mut lend!(check, Tokens), &mut check.cells, scrutinee)?;
    let began = check.checker.rules.counting().began();
    let walked = crate::statement_end::ends::settled(check, |check| {
        luminus_rules::Typing::part_apart(check, |check| match (path, first) {
            (Some(field), _) => Ok::<_, Stop>(check.typing().variable(Fresh::NEW, field)?),
            (None, Some(pattern)) => {
                crate::blocks::statement::taken_apart(check, scrutinee, pattern)
            }
            (None, None) => Ok(infer(check, scrutinee)?),
        })
    })?;
    let ended = luminus_checker_state::events::Event::ScrutineeEnded;
    luminus_checker_state::checker::happened(&mut check.checker, scrutinee, ended);
    walked.named(check, scrutinee, began)
}

/// The scrutinee of a `match` or of a binding by a pattern, walked and
/// named: its part and its value.
pub(crate) type Scrutinee = (Typed<luminus_rules::terms::Inferable>, Value);

/// A scrutinee written as fields of records from a local with no value,
/// opened in front of the statement in work a record at a time (`syntax.md`,
/// Refinement): the opening defines each record as its constructor over
/// the names of its fields (`Check::open_statement`), so what the `match`
/// learns of the last is learned of the path. The local of the last
/// field; none for any other scrutinee, or where no statement stands
/// in front.
fn refined_path<'s>(
    check: &mut luminus_checker_tokens::view::Tokens<'_, 's>,
    cells: &mut crate::places::cells::Cells,
    scrutinee: Node,
) -> Stopping<Option<luminus_rules::Local>> {
    let statement = check.checker.here.statement();
    let Some((head, steps)) = statement.path(scrutinee) else {
        return Ok(None);
    };
    let steps: Vec<&str> = steps.into_iter().map(|step| statement.text(step)).collect();
    if steps.is_empty()
        || !check
            .tokens
            .token_frames()
            .any::<luminus_checker_tokens::in_front::Front>()
    {
        return Ok(None);
    }
    let Some((mut at, _)) =
        luminus_checker_asking::heads::local_of(&check.checker.scope, statement.text(head))
    else {
        return Ok(None);
    };
    if check.checker.rules.converting().local_value(at).is_some()
        || crate::places::cells::cell_of(&*cells, at).is_some()
    {
        return Ok(None);
    }
    for step in steps {
        let type_ = check.checker.rules.local_type(at);
        let Some((fields, signs)) = field_signs(check.checker, type_)
            .refused_as_none()?
            .flatten()
        else {
            return Ok(None);
        };
        let Some(index) = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(step))
        else {
            return Ok(None);
        };
        let Some(bindings) =
            luminus_checker_tokens::in_front::opened_local(&mut check.tokens(), at, fields.count)?
        else {
            return Ok(None);
        };
        let Some(field) = bindings.get(index).copied() else {
            return Ok(None);
        };
        at = field;
    }
    Ok(Some(at))
}

/// The rule of a `match` once its scrutinee is walked: its term, its type
/// and its value. Where the type of the scrutinee, or the head of its
/// value, waits on an unknown, so does the `match`.
pub(crate) fn match_on<'s>(
    check: &mut Walking<'s>,
    node: Node,
    scrutinee: Node,
    branches: Children<'s>,
    walked: Settled<Scrutinee>,
    expected: Expected,
) -> Stopping<Typed> {
    let (typed, scrutinee_value) = walked.get();
    let (scrutinee_type, scrutinee_value) = (typed.type_(), *scrutinee_value);
    let rows = crate::patterns::rows::branches(check.checker.here.statement(), branches);
    // A split reads the type of the scrutinee, and one that takes it
    // apart by its constructors asks each whether it fits the value
    // (`Check::probe`), which reads its head. Rows that split nothing
    // read neither, and wait on nothing.
    let waits = crate::patterns::tree::split_waits(
        &mut check.asking(),
        scrutinee_type,
        scrutinee_value,
        &rows,
        None,
    )?;
    if let Some(on) = waits {
        // Its ends are walked when the walk is taken up, after its
        // statement may have gone on.
        let ends = crate::writes::ends_at(check, node);
        crate::meetings::decided_early::decided_before(check, node, ends)?;
        let step = Step::Match {
            node,
            scrutinee,
            branches,
            value: walked,
            expected,
            part: false,
        };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    case_on(
        check,
        (node, scrutinee),
        &rows,
        None,
        walked,
        Some(expected),
    )?
    .ok_or(luminus_rules::Wrong::malformed().into())
}

/// The rule of a `match`, or of a binding by a pattern, once its
/// scrutinee is walked and the type its rows read is known: a binding
/// is the `match` whose first row, its pattern, goes on with the rest of
/// the block (`rest`, with the sequence of the block), and its other rows
/// are the branches after `else` (`language/syntax.md`, Patterns in a
/// binding). The answer is the term of a `match`, and none for a
/// binding, whose statements are in the sequence of the block. The rows
/// take the scrutinee apart only once its statement is settled
/// (`scrutinee_walked`).
pub(crate) fn case_on<'s>(
    check: &mut Walking<'s>,
    (node, scrutinee): (Node, Node),
    rows: &[luminus_abstract_syntax::Branch],
    rest: Option<Node>,
    walked: Settled<Scrutinee>,
    expected: Option<Expected>,
) -> Stopping<Option<Typed>> {
    let take = luminus_checker_state::events::Event::RowsTake;
    luminus_checker_state::checker::happened(&mut check.checker, scrutinee, take);
    let statement = check.checker.here.statement();
    if !crate::patterns::tree::splits(statement, rows, rest) {
        // Rows that only name the scrutinee read nothing of it.
        let section = match rest {
            Some(_) => "syntax.md#blocks",
            None => "syntax.md#match",
        };
        let at = (node, scrutinee, section);
        return crate::patterns::rows::written(check, at, rows, rest, walked, None, expected);
    }
    // The rows read the type of the scrutinee here, where its statement
    // ended, whose head waits no longer (`luminus_checker_tokens`,
    // `stages.rs`, `pattern_asks`).
    let at = walked.boundary();
    luminus_checker_tokens::waits::stages::pattern_asks(
        &mut check.tokens(),
        at,
        walked.get().0.type_(),
    )?;
    // A `match` on an address takes apart the value in the cell, read for
    // its tag (`tags.rs`).
    let mut address = None;
    let walked =
        match crate::patterns::tags::in_cell(&mut check.tokens(), scrutinee, &walked.get().0)? {
            Some(read) => {
                let (walked, read_at) = walked.read_in_cell(check, read)?;
                address = Some(read_at);
                walked
            }
            None => walked,
        };
    let (scrutinee_type, scrutinee_value) = (walked.get().0.type_(), walked.get().1);
    // The ends of a binding are those of its block, whose value a branch
    // after `else` gives.
    let ends = match rest {
        Some(_) => crate::patterns::rows::in_block(check, |_, writing| Ok(writing.ends))?,
        None => crate::writes::ends_at(check, node),
    };
    // A rule that reads the motive before its branches reads it decided.
    if check.typing().reads_motive(scrutinee_type)? {
        crate::meetings::decided_early::decided_before(check, node, ends)?;
    }
    let sides = (scrutinee_type, scrutinee_value);
    if rest.is_none()
        && let Some(expected) = expected
        && let Some(cast) = transport(check, node, rows, sides, expected)?
    {
        // The cast holds the proof as its value written back, where
        // nothing is counted: the walk of the scrutinee stands nowhere.
        check.typing().given_up(walked.walked().0);
        return Ok(Some(cast));
    }
    // The branches after `else` give the value of the block, and a proof
    // is taken apart for what the block gives: the block has a type.
    let section = match rest {
        Some(_) => {
            let of_proof = check
                .checker
                .rules
                .converting()
                .is_proposition(scrutinee_type)
                .refused_as_none()?
                == Some(true);
            if !rows.is_empty() || of_proof {
                crate::patterns::rows::in_block(check, |check, writing| {
                    Ok(check
                        .typing()
                        .sequence_type(&mut writing.sequence)
                        .map(|_| ())?)
                })?;
            }
            "syntax.md#blocks"
        }
        None => "syntax.md#match",
    };
    crate::patterns::rows::written(
        check,
        (node, scrutinee, section),
        rows,
        rest,
        walked,
        address,
        expected,
    )
}
