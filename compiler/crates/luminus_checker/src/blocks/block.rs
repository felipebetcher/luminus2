//! A block and its statements (`language/syntax.md`, Blocks).
//!
//! A block is a loop over its statements, each by the rule of a statement
//! of a sequence (`statement.rs`), and is written as one sequence. A
//! block with no value gives the tuple of no field.
//!
//! The names of a block fill the frames of the rules' sequence in
//! chunks, since how many names a pattern binds is known only once the
//! type of its value is: each chunk is twice the one before, so a name is
//! found through O(log statements) frames while the block is checked_block,
//! and the sequence written is one, whose names the rules hold in one
//! frame.
//!
//! The sequence of a block is held by the front while a statement's value
//! is walked (`bound_in_front.rs`), and taken to add the statement once it is. A
//! binder of the block, or of the function or lambda whose body the
//! block is, that has a cell gets it where it is bound (`place.rs`).
//!
//! Time: O(1) for each statement beside the walk of its parts, and
//! O(log statements) for each name found while the block is checked_block.
//!
//! tidy(mentions_role): `Unit` and `Empty` as types, each taken by `as_expected` or the rule of a
//! type

use crate::blocks::binding::bind_walked;
use crate::blocks::statement::statement;
use crate::paths::path_end::{Closing, Leaves, leave};
use crate::statement_end::ends::ended;
use crate::walk::entries::{check_against, infer};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, Name, Node, TypeSource};
use luminus_checker_asking::unify::unknown_at;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{
    Answered as _, Reading as _, Refused, Stop, Stopping, node as at_node,
};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::roles::role_mention;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_state::waited::ForGood;
use luminus_checker_tokens::call::called::{no_value, refuted_body};
use luminus_checker_tokens::call::checked::checked;
use luminus_checker_tokens::in_front::{Front, Writing};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::view::Tokens;
use luminus_checker_tokens::view::TokensKept;
use luminus_checker_tokens::waits::stages::settled_in_scope;
use luminus_diagnostics::{Code, Message};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::{Expected, Shape, Typed, Value};

/// A block: its statements in a loop, each by the rule of a statement of
/// a sequence, then its value, against the type expected where there is
/// one. O(1) for each statement beside its walk, and no nesting for their
/// number.
pub(crate) fn block<'s>(
    check: &mut Walking<'s>,
    node: Node,
    items: Children<'s>,
    has_value: bool,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    let mut items: Vec<Node> = items.collect();
    let mut value = if has_value { items.pop() } else { None };
    // A jump that ends a block as its last statement ends it as its
    // value would (`language/values.md`, `loop`).
    if value.is_none()
        && let Some(&last) = items.last()
        && let Some(jump) = check.checker.here.statement().statement(last).expression()
        && crate::loops::jumps::is_jump(check, jump)
    {
        items.pop();
        value = Some(jump);
    }
    block_in(check, node, items, value, expected)
}

/// Replays the count of the statement just finished (`luminus_rules`,
/// `Check::count_finished`), where the replay reads it as the replay of
/// the whole definition would: where its block is a part of no statement
/// of another, so the parts being walked around it stand where they are
/// walked; the rules replay it only where every unknown made so far is
/// found, so no class it reads waits. Else it is replayed with a later
/// statement, or where the definition is whole. O(the sequences open),
/// beside the replay.
fn count_finished(check: &mut luminus_checker_tokens::view::Tokens<'_, '_>) {
    if check.checker.rules.limits().tuning.replayed != luminus_rules::Replayed::AtEachStatement {
        return;
    }
    let sequences = check
        .tokens
        .token_frames()
        .iter::<Front>()
        .filter(|(_, front)| matches!(front, Front::Writing(_) | Front::Closed))
        .count();
    if sequences != 1 {
        return;
    }
    check.checker.rules.counting().count_finished();
}

/// A block's statements, then its value: where it is an end of a part in
/// work, what that part's end gives (`path_end.rs`, `leave`).
fn block_in<'s>(
    check: &mut Walking<'s>,
    node: Node,
    items: Vec<Node>,
    value: Option<Node>,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    // The binders of the function or lambda whose body the block is that
    // have a cell get it at its head (`place.rs`).
    let owed = crate::places::place::body_binders(check, node);
    // What the first thread holds is in scope in the body of `main` from
    // its first statement (`root_module.rs`).
    let starts = crate::definitions::root_module::starts_here(
        &mut check.checker,
        &mut check.statement_walk,
        node,
    )?;
    if items.is_empty() && owed.is_empty() && !starts {
        // What the value leaves out is answered by a hypothesis while the
        // scope of the block stands; the rest waits for the statement
        // around the block. The block is not the body of `main`.
        let depth = check.checker.scope.entries().len();
        let settings = (Lent(true), crate::walk::statement::MainBody(None));
        return settled_in_scope(check, |check| {
            luminus_structures::setting::with(check, settings, |check| {
                leave(check, node, value, Leaves::Block(depth), expected)
            })
        });
    }
    let depth = check.checker.scope.entries().len();
    // The block is a front: a part of a statement, or of its value, that
    // gives a new value is bound in it.
    let mut writing = Writing::new(&mut check.tokens(), items.len(), expected);
    writing.ends = crate::writes::ends_at(check, node);
    // A name the block binds to a module is bound to the end of the
    // block. A path that leaves the body of `main` leaves what `main` may
    // leave (`root_module.rs`, `left`); a block inside it opens at the
    // same depth where nothing is bound before it, and its paths leave
    // to the body, not out of it.
    let (writing, walked) =
        luminus_checker_tokens::in_front::in_sequence(check, writing, |check| {
            let names = (
                luminus_checker_state::checker::NamesOfBlock,
                crate::walk::statement::MainBody(starts.then_some(depth)),
            );
            luminus_structures::setting::with(check, names, |check| {
                statements_and_value(check, (node, depth), (items, owed), value)
            })
        })?;
    writing.finish(&mut check.tokens(), depth, walked?)
}

/// The statements of a block in its front, then its value, which leaves
/// it to `depth` (`block_in`).
fn statements_and_value<'s>(
    check: &mut Walking<'s>,
    (node, depth): (Node, usize),
    (items, owed): (Vec<Node>, Vec<Name>),
    value: Option<Node>,
) -> Stopping<Typed> {
    let mut walked = Ok(());
    if !owed.is_empty() {
        let begun = check.checker.rules.counting().statement_depth();
        statement_begins(&mut check.tokens, begun, false);
        walked = ended(check, |check| {
            crate::places::place::binder_cells(check, node, &owed)
        })
        .map_err(|stop| {
            let ended = luminus_checker_report::blame::open_where_it_ends(
                &mut check.checker,
                stop,
                at_node(node),
            );
            luminus_checker_report::blame::blame_ended(&mut check.checker, ended, at_node(node))
        });
    }
    for item in items {
        if walked.answer().is_none() {
            break;
        }
        let first = check.checker.scope.entries().len();
        let begun = check.checker.rules.counting().statement_depth();
        statement_begins(&mut check.tokens, begun, false);
        walked = ended(check, |check| Ok(statement(check, item)?))
            // What lives for the statement, an access a fact thawed and
            // the cell of a value in no place, ends with it, as on a path
            // that leaves it before (`path_end.rs`).
            .and_then(|()| crate::paths::path_end::close(check, item, first, Closing::Statement))
            .and_then(|()| crate::statement_end::members_owed::members_end(check))
            .map_err(|stop| {
                let ended = luminus_checker_report::blame::open_where_it_ends(
                    &mut check.checker,
                    stop,
                    at_node(item),
                );
                luminus_checker_report::blame::blame_ended(&mut check.checker, ended, at_node(item))
            });
        if walked.answer().is_none() {
            break;
        }
        count_finished(&mut check.tokens());
    }
    // A statement that takes a value apart with other branches gave the
    // block the type those branches have.
    let expected = match check
        .tokens
        .token_frames()
        .last::<luminus_checker_tokens::in_front::Front>()
    {
        Some(Front::Writing(writing)) => writing.sequence.expected(),
        _ => None,
    };
    // The block's value leaves it, and the cells it bound end on the way
    // (`path_end.rs`).
    walked.map_err(Stop::from).and_then(|()| {
        settled_in_scope(check, |check| {
            leave(check, node, value, Leaves::Block(depth), expected)
        })
    })
}

/// Whether a type is the unit, where that is known: none where it waits,
/// or is no type the rules read so. A block whose value is of such a type
/// is checked against the type expected, which solves it or refuses
/// (`language/syntax.md`, Blocks). O(the head of the type).
pub(crate) fn unit_where_known(
    check: &mut luminus_rules::Check<'_>,
    type_: Value,
) -> Stopping<Option<bool>> {
    use luminus_checker_state::waited::Waited;
    Ok(
        match check
            .is_the_unit(type_)
            .decided()
            .answered_for_good(ForGood::MessageOnly)?
        {
            Some(Ok(unit)) => Some(unit),
            Some(Err(Refused { .. })) | None => None,
        },
    )
}

/// The statement in work of the sequence in work begins at `begun`;
/// where `unless_lent`, not in a sequence lent to a block with no
/// statement of its own.
pub(super) fn statement_begins(
    check: &mut TokensKept<'_>,
    begun: luminus_rules::StatementDepth,
    unless_lent: bool,
) {
    check.change_last_frame::<Front, ()>(|front| {
        let Front::Writing(writing) = front else {
            return ((), Box::new(|_| {}));
        };
        if unless_lent && writing.lent {
            return ((), Box::new(|_| {}));
        }
        let before = std::mem::replace(&mut writing.statement, begun);
        (
            (),
            Box::new(move |front| {
                if let Front::Writing(writing) = front {
                    writing.statement = before;
                }
            }),
        )
    });
}

/// Whether the sequence in work is lent to a block with no statement of
/// its own (`Writing::lent`), for the extent of a walk
/// (`luminus_structures`, `setting.rs`).
struct Lent(bool);

impl<'s> luminus_structures::setting::Setting<Walking<'s>> for Lent {
    type Before = bool;

    fn put(self, check: &mut Walking<'s>, _: luminus_structures::setting::Bracket) -> bool {
        lend(&mut check.tokens(), self.0)
    }

    fn put_back(before: bool, check: &mut Walking<'s>, _: luminus_structures::setting::Bracket) {
        lend(&mut check.tokens(), before);
    }
}

/// Says whether the sequence in work is lent (`Lent`), and gives what
/// it said before.
fn lend(check: &mut luminus_checker_tokens::view::Tokens<'_, '_>, lent: bool) -> bool {
    check
        .tokens
        .change_last_frame::<Front, bool>(|front| {
            let before = match front {
                Front::Writing(writing) => std::mem::replace(&mut writing.lent, lent),
                Front::Body(_, _, _, body) => std::mem::replace(body, lent),
                Front::Closed => return (false, Box::new(|_| {})),
            };
            (
                before,
                Box::new(move |front| match front {
                    Front::Writing(writing) => writing.lent = before,
                    Front::Body(_, _, _, body) => *body = before,
                    Front::Closed => {}
                }),
            )
        })
        .unwrap_or(false)
}

/// Whether a value takes the type expected of it, where a `Unit` is
/// expected and it is asked whether it has one: a constructor and a hole
/// do, a block and a `match` hand the type on to what they end in, and a
/// loop to its exits (`language/values.md`, `loop`, Exits: "The value has
/// the expected type"), which are asked there. Any other is walked first
/// and LUS2027 where it is no `Unit`.
pub(crate) fn takes_its_type(check: &Walking<'_>, value: Node) -> bool {
    match check.checker.here.statement().type_source(value) {
        // A constructor takes its type from where it stands, with its
        // entries or not (`language/syntax.md`, Application, Constructors).
        TypeSource::Constructor { .. } | TypeSource::Hole | TypeSource::EndsIn => true,
        TypeSource::Named
        | TypeSource::Own
        | TypeSource::Lambda
        | TypeSource::Literal { .. }
        | TypeSource::Tuple
        | TypeSource::List
        | TypeSource::Array
        | TypeSource::Arithmetic(_) => false,
    }
}

/// The term and the type of what a block ends in (`language/syntax.md`,
/// Blocks). A block with no value is, where a type is expected, the
/// value of that type with every entry left out: the tuple, or the one
/// constructor of a `type`, each field found as a binder left out is.
/// Where nothing is expected it is the value of `Unit`. A value given
/// where the `Unit` of a function with no `->` is expected, and that is
/// no `Unit`, is LUS2027. A tuple where the type expected is an unknown
/// gives its own type, which solves the unknown: the motive of a `match`
/// or the value of a meeting is solved by an end (`language/syntax.md`,
/// `match`, The motive), and a tuple, which waits for the type expected
/// of it elsewhere, would wait on what only it fixes.
// tidy(decides shape): a body with no value at a tuple, a record or an unknown type
pub(crate) fn block_value(
    check: &mut Walking<'_>,
    node: Node,
    value: Option<Node>,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    match (value, expected) {
        (Some(value), Some(expected))
            if check
                .checker
                .here
                .statement()
                .expression(value)
                .tuple()
                .is_some()
                && check
                    .checker
                    .rules
                    .converting()
                    .waits_on(expected.type_())?
                    .is_some() =>
        {
            let typed = infer(check, value)?;
            checked(&mut check.tokens(), value, typed, expected)
        }
        (Some(value), Some(expected)) => {
            if !takes_its_type(check, value)
                && unit_where_known(&mut check.checker.rules, expected.type_())? == Some(true)
            {
                let typed = infer(check, value)?;
                if unit_where_known(&mut check.checker.rules, typed.type_())? == Some(false) {
                    return Err(check.checker.error_found_by(
                        Code::BlockHasValue,
                        "syntax.md#blocks",
                        at_node(value),
                        Message::new("no value is expected here: end the statement with `;`"),
                    ));
                }
                return checked(&mut check.tokens(), value, typed, expected);
            }
            Ok(check_against(check, value, expected)?)
        }
        (Some(value), None) => Ok(infer(check, value)?),
        (None, None) => unit(&mut check.tokens(), node),
        (None, Some(expected)) => {
            // An end of the type of the environment in force waits for
            // the environment to close, once the body is whole
            // (`environment.rs`).
            if let Some(on) =
                crate::functions::environment::awaited(&mut check.tokens(), expected.type_())?
            {
                let step = crate::walk::steps::Step::End { node, expected };
                return crate::walk::steps::postpone(
                    check,
                    step,
                    Some(expected),
                    on,
                    at_node(node),
                );
            }
            let weak = check
                .checker
                .rules
                .converting()
                .weak_head(expected.type_())?;
            match check.typing().shape(weak)? {
                // A body that ends with no value leaves every field of a
                // result tuple out; in a branch no value reaches, it is
                // the refutation of the branch.
                (Shape::TupleType, _) | (Shape::Rigid(..), _)
                    if let Some(built) = luminus_checker_tokens::call::called::built(
                        &mut check.tokens(),
                        node,
                        expected,
                    )? =>
                {
                    Ok(built)
                }
                (Shape::Unknown { .. }, _) => {
                    let typed = unit(&mut check.tokens(), node)?;
                    checked(&mut check.tokens(), node, typed, expected)
                }
                // Where the hypotheses in scope contradict, the body is
                // the refutation.
                _ => {
                    let unreached = check.tokens.is_unreached();
                    match refuted_body(&mut check.tokens(), node, expected, unreached)? {
                        Some(typed) => Ok(typed),
                        None => Err(no_value(&mut check.tokens(), node)),
                    }
                }
            }
        }
    }
}

/// A statement of `Empty` the contradiction in scope decides, bound where
/// the walk stands: the path then holds a value of a type no constructor
/// of which can be built, so it has ended there and what it leaves is
/// excused (`language/syntax.md`, A branch that contradicts; the count's
/// `never_returns`). False, with nothing bound, where the hypotheses in
/// scope do not contradict. O(one decided goal).
pub(crate) fn contradiction_bound(check: &mut Walking<'_>, node: Node) -> Stopping<bool> {
    use luminus_checker_state::checker::Tried;
    let Some(empty) = check.checker.members.offered(Role::Empty) else {
        return Ok(false);
    };
    let empty = role_mention(&mut check.checker, empty)?;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let mut decided = false;
        let mut walk = |check: &mut Walking<'_>| {
            let asked = check.typing().as_expected(&empty)?;
            let (hole, proof) = unknown_at(check.checker(), asked, at_node(node), Purpose::Hole)?;
            decided = luminus_checker_search::driver::contradicted(
                &mut check.searching(),
                hole,
                asked.type_(),
                at_node(node),
            )?;
            Ok(proof)
        };
        bind_walked(check, node, &mut walk)?;
        Ok(match decided {
            true => Tried::Kept(()),
            false => Tried::GivenUp(()),
        })
    })?;
    Ok(matches!(tried, Tried::Kept(())))
}

/// The prelude's `Unit` as a type, typed by the rule of a mention.
pub(crate) fn unit_typed(check: &mut Checker<'_>, node: Node) -> Stopping<Typed> {
    let unit = check.needed(
        Role::Unit,
        at_node(node),
        "a function with no `->` and a block with no value",
    )?;
    role_mention(check, unit)
}

/// The value of `Unit` and its type: what a block with no value is where
/// nothing is expected of it.
fn unit(check: &mut Tokens<'_, '_>, node: Node) -> Stopping<Typed> {
    let type_ = unit_typed(check.checker, node)?;
    let expected = check.typing().as_expected(&type_)?;
    luminus_checker_tokens::call::called::constructed(check, node, expected)
}
