//! A block and its statements (`language/syntax.md`, Blocks).
//!
//! A block is a loop over its statements, each by the rule of a statement
//! of a sequence, and is written as one sequence. A pattern that takes a
//! tuple or a record apart is one statement that opens the value, and a
//! pattern inside it one more statement on that field, so patterns are
//! flat in the sequence whatever their nesting. A `match` on a record is
//! written the same way, since a record is taken apart by its fields
//! alone. A block with no value gives the tuple of no field.
//!
//! The names of a block fill the frames of the rules' sequence in
//! chunks, since how many names a pattern binds is known only once the
//! type of its value is: each chunk is twice the one before, so a name is
//! found through O(log statements) frames while the block is checked_block,
//! and the sequence written is one, whose names the rules hold in one
//! frame.
//!
//! The sequence of a block is held by the front while a statement's value
//! is walked (`front.rs`), and taken to add the statement once it is. A
//! binder of the block, or of the function, lambda or branch whose body
//! the block is, that has a cell gets it where it is bound (`places.rs`).
//!
//! Time: O(1) for each statement beside the walk of its parts, and
//! O(log statements) for each name found while the block is checked_block.

use luminus_checker_state::checker::{Answered as _, Reading as _};
use luminus_diagnostics::{Code, Message};

use luminus_reduced::{Children, Expression, Head, Name, Node, Pattern, StatementForm};
use luminus_rules::{Expected, Fresh, Shape, Typed, Value};

use crate::constructors::marked_type;
use crate::ends::settle_statement;
use crate::expression::{check_against, infer, not_built, operand, written_type};
use crate::layer::Walking;
use crate::paths::{Closing, Leaves, leave};
use luminus_checker_asking::unify::{Since, unknown_at};
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::{Refused, Stop, Stopping, name as at_name, node as at_node};
use luminus_checker_state::roles::role_mention;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_tokens::called::{no_value, refuted_body};
use luminus_checker_tokens::checked::{checked, stand_at};
use luminus_checker_tokens::in_front::Front;
use luminus_checker_tokens::in_front::Writing;
use luminus_names::marks::{Marking, marking};
use luminus_names::names::Stands;
use luminus_names::role_table::Role;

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
        && let StatementForm::Expression(jump) = check.state.statement().statement(last)
        && crate::loops::is_jump(check, jump)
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
fn count_finished(check: &mut Walking<'_>) {
    if check.limits().tuning.replayed != luminus_rules::Replayed::AtEachStatement {
        return;
    }
    let sequences = check
        .token_frames()
        .iter::<Front>()
        .filter(|(_, front)| matches!(front, Front::Writing(_) | Front::Closed))
        .count();
    if sequences != 1 {
        return;
    }
    check.count_finished();
}

/// A block's statements, then its value: where it is an end of a part in
/// work, what that part's end gives (`paths.rs`, `leave`).
fn block_in<'s>(
    check: &mut Walking<'s>,
    node: Node,
    items: Vec<Node>,
    value: Option<Node>,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    // The binders of the function, lambda or branch whose body the block
    // is that have a cell get it at its head (`places.rs`).
    let owed = crate::places::body_binders(check, node);
    // What the first thread holds is in scope in the body of `main` from
    // its first statement (`root_module.rs`).
    let starts = crate::root_module::starts_here(check, node)?;
    if items.is_empty() && owed.is_empty() && !starts {
        // What the value leaves out is answered by a hypothesis while the
        // scope of the block stands; the rest waits for the statement
        // around the block.
        let since = Since::begin(check);
        let depth = check.state.scope().len();
        let lent = lend(check, true);
        let written = leave(check, node, value, Leaves::Block(depth), expected);
        lend(check, lent);
        luminus_checker_tokens::stages::settle_hypotheses(check, since)?;
        return written;
    }
    let run = &check.below.state;
    let depth = run.scope().len();
    // A name the block binds to a module is bound to the end of the
    // block.
    let aliases = run.surrounding();
    // The block is a front: a part of a statement, or of its value, that
    // gives a new value is bound in it.
    let mut writing = Writing::new(check, items.len(), expected);
    writing.ends = crate::writes::ends_at(check, node);
    check.push_frame(Front::Writing(writing));
    let mut walked = Ok(());
    // A path that leaves the body of `main` leaves what `main` may leave
    // (`root_module.rs`, `left`).
    let around_main = match starts {
        true => check.of_statement.main_body.replace(depth),
        false => check.of_statement.main_body,
    };
    if !owed.is_empty() {
        let begun = check.statement_depth();
        statement_begins(check, begun, false);
        let since = Since::begin(check);
        walked = crate::places::binder_cells(check, node, &owed)
            .and_then(|()| settle_statement(check, since))
            .map_err(|stop| luminus_checker_report::blame::blame_ended(check, stop, at_node(node)));
    }
    for item in items {
        if walked.answer().is_none() {
            break;
        }
        let first = check.state.scope().len();
        let begun = check.statement_depth();
        statement_begins(check, begun, false);
        let since = Since::begin(check);
        walked = statement(check, item)
            .and_then(|()| settle_statement(check, since))
            // What lives for the statement, an access a fact thawed and
            // the cell of a value in no place, ends with it, as on a path
            // that leaves it before (`paths.rs`).
            .and_then(|()| crate::paths::close(check, item, first, Closing::Statement))
            .map_err(|stop| luminus_checker_report::blame::blame_ended(check, stop, at_node(item)));
        if walked.answer().is_none() {
            break;
        }
        count_finished(check);
    }
    // A statement that takes a value apart with other branches gave the
    // block the type those branches have.
    let expected = match check
        .token_frames()
        .last::<luminus_checker_tokens::in_front::Front>()
    {
        Some(Front::Writing(writing)) => writing.sequence.expected(),
        _ => None,
    };
    // The block's value leaves it, and the cells it bound end on the way
    // (`paths.rs`).
    let walked = walked.map_err(Stop::from).and_then(|()| {
        let since = Since::begin(check);
        let written = leave(check, node, value, Leaves::Block(depth), expected)?;
        luminus_checker_tokens::stages::settle_hypotheses(check, since)?;
        Ok(written)
    });
    check.of_statement.main_body = around_main;
    check.state.return_to_aliases(aliases);
    let Front::Writing(writing) = check.pop_frame::<Front>()? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    writing.finish(check, depth, walked?)
}

/// Whether a type is the unit, where that is known: none where it waits,
/// or is no type the rules read so. A block whose value is of such a type
/// is checked against the type expected, which solves it or refuses
/// (`language/syntax.md`, Blocks). O(the head of the type).
pub(crate) fn unit_where_known(check: &mut Walking<'_>, type_: Value) -> Stopping<Option<bool>> {
    match check.is_the_unit(type_).decided() {
        Ok(Ok(unit)) => Ok(Some(unit)),
        Ok(Err(Refused { .. })) | Err(Stop::Waits(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// The statement in work of the sequence in work begins at `begun`;
/// where `unless_lent`, not in a sequence lent to a block with no
/// statement of its own.
fn statement_begins(
    check: &mut Walking<'_>,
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

/// Says whether the sequence in work is lent to a block with no
/// statement of its own (`Writing::lent`), and gives what it said before.
fn lend(check: &mut Walking<'_>, lent: bool) -> bool {
    check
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

/// The sequence of the block in work, taken to add a statement to it.
pub(crate) fn writing<'s>(check: &mut Walking<'s>) -> Stopping<Writing<'s>> {
    luminus_checker_tokens::in_front::take(check)
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// Whether a value takes the type expected of it, where a `Unit` is
/// expected and it is asked whether it has one: a constructor and a hole
/// do, and a block and a `match` hand the type on to what they end in,
/// which is asked there. Any other is walked first and LUS2027 where it
/// is no `Unit`.
pub(crate) fn takes_its_type(check: &Walking<'_>, value: Node) -> bool {
    let statement = check.state.statement();
    match statement.expression(value) {
        Expression::Constructor { .. }
        | Expression::Hole
        | Expression::Block { .. }
        | Expression::Match { .. } => true,
        // A constructor takes its type from where it stands, with its
        // entries or not (`language/syntax.md`, Application, Constructors).
        Expression::Operand { primary, .. } => {
            matches!(
                statement.expression(primary),
                Expression::Constructor { .. }
            )
        }
        _ => false,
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
pub(crate) fn block_value(
    check: &mut Walking<'_>,
    node: Node,
    value: Option<Node>,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    match (value, expected) {
        (Some(value), Some(expected))
            if matches!(
                check.state.statement().expression(value),
                Expression::Tuple { .. }
            ) && check.waits_on(expected.type_())?.is_some() =>
        {
            let typed = infer(check, value)?;
            checked(check, value, typed, expected)
        }
        (Some(value), Some(expected)) => {
            if !takes_its_type(check, value)
                && unit_where_known(check, expected.type_())? == Some(true)
            {
                let typed = infer(check, value)?;
                if unit_where_known(check, typed.type_())? == Some(false) {
                    return Err(check.state.error_found_by(
                        Code::BlockHasValue,
                        "syntax.md#blocks",
                        at_node(value),
                        Message::new("no value is expected here: end the statement with `;`"),
                    ));
                }
                return checked(check, value, typed, expected);
            }
            check_against(check, value, expected)
        }
        (Some(value), None) => infer(check, value),
        (None, None) => unit(check, node),
        (None, Some(expected)) => {
            // The body of a lambda with an environment closes it before
            // its end meets the result, which may be of its type
            // (`environment.rs`).
            if check.of_statement.body == Some(node) {
                crate::environment::closes(check)?;
            }
            let weak = check.weak_head(expected.type_())?;
            match check.shape(weak)? {
                // A body that ends with no value leaves every field of a
                // result tuple out; in a branch no value reaches, it is
                // the refutation of the branch.
                (Shape::TupleType, _) | (Shape::Rigid(..), _)
                    if let Some(built) =
                        luminus_checker_tokens::called::built(check, node, expected)? =>
                {
                    Ok(built)
                }
                (Shape::Unknown { .. }, _) => {
                    let typed = unit(check, node)?;
                    checked(check, node, typed, expected)
                }
                // Where the hypotheses in scope contradict, the body is
                // the refutation.
                _ => {
                    let unreached = check.is_unreached();
                    match refuted_body(check, node, expected, unreached)? {
                        Some(typed) => Ok(typed),
                        None => Err(no_value(check, node)),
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
    let Some(empty) = role_mention(check, Role::Empty)? else {
        return Ok(false);
    };
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let mut decided = false;
        let mut walk = |check: &mut Walking<'_>| {
            let asked = check.as_expected(&empty)?;
            let (hole, proof) = unknown_at(check, asked, at_node(node), Purpose::Hole)?;
            decided = luminus_checker_search::deciders::contradicted(
                check,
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
pub(crate) fn unit_typed(check: &mut Walking<'_>, node: Node) -> Stopping<Typed> {
    match role_mention(check, Role::Unit)? {
        Some(unit) => Ok(unit),
        None => Err(check.state.error_found_by(
            Code::UnknownName,
            "library.md#roles",
            at_node(node),
            Message::new(
                "a function with no `->` and a block with no value read the role `Unit`, which no declaration of this run plays",
            ),
        )),
    }
}

/// The value of `Unit` and its type: what a block with no value is where
/// nothing is expected of it.
pub(crate) fn unit(check: &mut Walking<'_>, node: Node) -> Stopping<Typed> {
    let type_ = unit_typed(check, node)?;
    let expected = check.as_expected(&type_)?;
    luminus_checker_tokens::called::constructed(check, node, expected)
}

/// What a value a block binds by name is: a `type`, a function whose
/// signature was read (`local.rs`), or any other value.
enum ByName {
    Type,
    Function(crate::local::Function),
    Value,
}

/// What a value a block binds by name is: a `type` is a member of its
/// own, and so is a function with a key where code runs, whose signature
/// is read here, once (`local.rs`).
fn bound_by_name(check: &mut Walking<'_>, value: Node) -> Stopping<ByName> {
    let statement = check.state.statement();
    let form = match marking(statement, value) {
        Marking::Type(_, operand) => operand,
        _ => value,
    };
    let in_front = check
        .token_frames()
        .any::<luminus_checker_tokens::in_front::Front>();
    if matches!(statement.expression(form), Expression::Type { .. }) {
        return Ok(match in_front {
            true => ByName::Type,
            false => ByName::Value,
        });
    }
    if !check.position_here().in_code()
        || !in_front
        || !matches!(statement.expression(value), Expression::Function { .. })
    {
        return Ok(ByName::Value);
    }
    crate::local::read(check, value).map(ByName::Function)
}

/// A value a block binds by name that is not a plain value (`bound_by_name`):
/// the member of its own, or the function with the signature read.
fn member_or_function(
    check: &mut Walking<'_>,
    item: Node,
    (name, value): (Name, Node),
    by_name: ByName,
) -> Stopping<()> {
    let statement = check.state.statement();
    match by_name {
        ByName::Type => {
            let (class, form) = match marking(statement, value) {
                Marking::Type(class, operand) => (Some(class), operand),
                _ => (None, value),
            };
            crate::local::type_(check, name, class, form)
        }
        ByName::Function(crate::local::Function::Member(signature)) => {
            crate::local::function(check, name, value, signature)
        }
        ByName::Function(crate::local::Function::InBody(signature)) => {
            let mut signature = Some(signature);
            let mut walk = |check: &mut Walking<'_>| {
                let signature = signature.take().ok_or(luminus_rules::Wrong::malformed())?;
                crate::expression::infer_function(check, value, signature)
            };
            let (_, binding) = bind_with(check, Some(name), None, value, Some(&mut walk))?;
            addressed(check, item, name, binding)
        }
        ByName::Value => Err(luminus_rules::Wrong::malformed().into()),
    }
}

/// A binding of the source just made: one that hides a variable a loop
/// in work writes is marked so (`writes.rs`, `hiding`), and one that has a
/// cell (`places.rs`, `has_cell`) has its name stand for the cell from
/// here on.
pub(crate) fn addressed<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Name,
    binding: Value,
) -> Stopping<()> {
    crate::writes::hiding(check, check.state.statement().text(name), binding);
    let Value::Local(local) = binding else {
        return Ok(());
    };
    if !crate::places::has_cell(check, name, local)? {
        return Ok(());
    }
    crate::cells::bind(check, item, name, local)
}

pub(crate) fn statement<'s>(check: &mut Walking<'s>, item: Node) -> Stopping<()> {
    let source = check.state.statement();
    if module_bound(check, item)? {
        return Ok(());
    }
    // A `type` a block binds by name, and a function with a key where
    // code runs, is a member of its own (`local.rs`).
    let by_name = match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type: None,
            value,
            ..
        } => Some((name, value, bound_by_name(check, value)?)),
        StatementForm::Binding {
            pattern,
            value,
            exits: None,
        } => match source.pattern(pattern).bare() {
            Some(name) => Some((name, value, bound_by_name(check, value)?)),
            None => None,
        },
        _ => None,
    };
    if let Some((name, value, by_name)) = by_name
        && !matches!(by_name, ByName::Value)
    {
        return member_or_function(check, item, (name, value), by_name);
    }
    match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type: Some(declared_type),
            value,
            ..
        } if crate::starts::is_start(check.state.statement(), value)
            && crate::starts::binding(check, item, name, declared_type, value)? =>
        {
            Ok(())
        }
        StatementForm::Definition {
            name,
            declared_type: None,
            value,
            ..
        } if frame_array_bound(check, item, name, value)? => Ok(()),
        StatementForm::Definition {
            name,
            declared_type,
            value,
            ..
        } => {
            let (_, binding) = bind(
                check,
                Some(name),
                declared_type.map(Declared::Written),
                value,
            )?;
            addressed(check, item, name, binding)
        }
        // A loop as a statement gives no value: its exits give none, and
        // a `break` with one is LUS2027 (`paths.rs`).
        StatementForm::Expression(value)
            if matches!(
                check.state.statement().expression(value),
                Expression::Loop { .. }
            ) =>
        {
            let unit = unit_typed(check, value)?;
            let unit = check.value(&unit)?;
            bind(check, None, Some(Declared::Of(unit, false)), value).map(|_| ())
        }
        StatementForm::Expression(value) => bind(check, None, None, value).map(|_| ()),
        StatementForm::Binding {
            pattern,
            value,
            exits,
        } => {
            let others: Vec<(Node, Node)> = exits
                .into_iter()
                .flatten()
                .filter_map(|branch| source.branch(branch))
                .map(|branch| (branch.pattern, branch.body))
                .collect();
            match source.pattern(pattern) {
                Pattern::Binder {
                    name: Some(name),
                    alias: None,
                } if others.is_empty() && frame_array_bound(check, item, name, value)? => Ok(()),
                Pattern::Binder {
                    name: Some(name),
                    alias: None,
                } if others.is_empty() => {
                    let (_, binding) = bind(check, Some(name), None, value)?;
                    addressed(check, item, name, binding)
                }
                Pattern::Binder {
                    name: None,
                    alias: None,
                } if others.is_empty() => bind(check, None, None, value).map(|_| ()),
                _ => {
                    // The rows decide where the value stands, so it is
                    // walked apart (`rows.rs`).
                    let began = check.began();
                    let since = Since::begin(check);
                    // A tuple pattern on an operator names its result
                    // and its equation.
                    let walked = luminus_rules::Typing::part_apart(check, |check| {
                        let tuple = matches!(
                            source.pattern(pattern),
                            Pattern::Apart {
                                head: Head::Tuple,
                                ..
                            }
                        );
                        match (tuple, source.expression(value)) {
                            (true, Expression::Operation { operands, .. }) => {
                                stand_at(check, at_node(value));

                                crate::operators::operation(
                                    check,
                                    value,
                                    operands,
                                    None,
                                    crate::operators::Read::Whole,
                                )
                                .map_err(|stop| blame(check, stop, at_node(value)))
                            }
                            // And so on the function of an operation.
                            (true, Expression::Operand { primary, postfixes }) => {
                                let whole = crate::operators::Read::Whole;
                                operand(check, value, primary, postfixes, whole)
                            }
                            _ => infer(check, value),
                        }
                    })?;
                    // The pattern is the last thing its statement does with
                    // the value: where the value's type waits, what the
                    // statement left open is filled first, as at its end, so
                    // a lambda that waited for its statement, and its
                    // environment, fix the type the rows open
                    // (`language/syntax.md`, Lambdas).
                    if check.waits_on(walked.type_())?.is_some() {
                        settle_statement(check, since)?;
                    }
                    // A value a pattern opens has a name.
                    let typed = crate::front::named_with_its_type(check, value, began, walked)?;
                    let type_ = typed.type_();
                    let mut writing = writing(check)?;
                    writing.new_statement();
                    // The other branches give the value of the block, and
                    // a proof is taken apart for what the block gives.
                    let of_proof = check.is_proposition(type_).refused_as_none()? == Some(true);
                    let typed_block = match others.is_empty() && !of_proof {
                        true => Ok(()),
                        false => block_type(check, &mut writing),
                    };
                    if let Err(stop) = typed_block {
                        luminus_checker_tokens::in_front::put(check, writing);
                        return Err(stop);
                    }
                    let written = value;
                    let value = check.value(&typed)?;
                    let bound = crate::rows::bind_rows(
                        check,
                        &mut writing,
                        "syntax.md#blocks",
                        item,
                        written,
                        pattern,
                        &others,
                        (typed, value),
                    );
                    luminus_checker_tokens::in_front::put(check, writing);
                    bound?;
                    // A field the pattern binds that has a cell gets it.
                    crate::places::pattern_cells(check, item, pattern)
                }
            }
        }
        StatementForm::Write { name, steps, value } => {
            crate::writes::write(check, item, name, steps, value)
        }
        _ => Err(not_built(
            check,
            item,
            "this statement in a block",
            "syntax.md#blocks",
        )),
    }
}

/// A statement of a block that binds a module, a field of one, or names
/// by a pattern on a module: each name is bound, to the end of the
/// block, to what the path ends in, and the sequence gets no statement,
/// since a module has no term. Answers whether the statement was one.
fn module_bound<'s>(check: &mut Walking<'s>, item: Node) -> Stopping<bool> {
    let source = check.state.statement();
    let (pattern, value) = match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type: None,
            value,
            ..
        } => (Err(name), value),
        StatementForm::Binding {
            pattern,
            value,
            exits: None,
        } => match source.pattern(pattern) {
            Pattern::Binder {
                name: Some(name),
                alias: None,
            } => (Err(name), value),
            Pattern::Apart {
                head: Head::Tuple,
                fields,
                alias: None,
            } => (Ok(fields), value),
            _ => return Ok(false),
        },
        _ => return Ok(false),
    };
    let Some(stands) = luminus_checker_state::resolve::stands_for(check, value)? else {
        return Ok(false);
    };
    // A name bound to a member is the member's: its mention is walked
    // where the statement stands, so the rules say what they refuse of a
    // mention there, as of the static cell anywhere but as the whole
    // value of a definition (`language/values.md`, `memory.static`).
    if pattern.answer().is_none() && matches!(stands, Stands::Member(..)) {
        let walked = luminus_rules::Typing::part_apart(check, |check| {
            crate::expression::infer(check, value)
        })?;
        check.given_up(walked);
    }
    let run = &mut check.below.state;
    match (pattern, stands) {
        (Err(name), stands) => run.bind_alias(source.text(name), stands),
        (Ok(fields), Stands::Module(module)) => {
            for entry in fields {
                let entry = source.entry(entry);
                let Some(bound) = source.pattern(entry.value).bare() else {
                    return Err(run.error_found_by(
                        Code::StatementNotAllowedHere,
                        "syntax.md#modules-and-visibility",
                        at_node(entry.value),
                        Message::new(
                            "an entry of a pattern on a module is `name` or `name = other`",
                        ),
                    ));
                };
                let field = entry.name.unwrap_or(bound);
                match module.field(source.text(field)) {
                    (luminus_names::names::Found::Public, Some(stands)) => {
                        run.bind_alias(source.text(bound), stands);
                    }
                    (found, _) => {
                        return Err(luminus_checker_state::resolve::no_field(
                            run, module, field, found,
                        ));
                    }
                }
            }
        }
        // A pattern on a value takes the value apart.
        (Ok(_), _) => return Ok(false),
    }
    Ok(true)
}

/// The rule of a statement that binds one name: its declared type and its
/// value against it, or its value and the type found for it written back.
/// The sequence is that of the front, which stays one while the value is
/// walked, so that a part of the value is bound in front of the
/// statement. The answer is the level of the name, and the binding.
/// The type a statement that binds one name declares.
#[derive(Clone, Copy)]
pub(crate) enum Declared {
    /// As the source writes it.
    Written(Node),
    /// The type of the local a write hides, and whether that local is a
    /// constant, which the write keeps.
    Of(Value, bool),
}

/// A statement of the block in work that binds a value the source writes
/// to no name, of a type: the value of an exit of a loop, which runs as a
/// statement does whatever its type (`writes.rs`, `exit`). The answer is
/// the name.
/// In a sequence lent to a block with no statement of its own, the value
/// is a part of the statement in work, and is bound in front of it.
pub(crate) fn bind_unnamed(
    check: &mut Walking<'_>,
    value: Node,
    type_: Option<Value>,
) -> Stopping<Value> {
    let begun = check.statement_depth();
    statement_begins(check, begun, true);
    let declared = type_.map(|type_| Declared::Of(type_, false));
    bind(check, None, declared, value).map(|(_, binding)| binding)
}

/// The statement of a write, `mutable name = value;`: a new local of the
/// name, of the type of the local it hides (`writes.rs`, `write`).
pub(crate) fn bind_written(
    check: &mut Walking<'_>,
    name: Name,
    (type_, constant): (Value, bool),
    value: Node,
) -> Stopping<Value> {
    bind(
        check,
        Some(name),
        Some(Declared::Of(type_, constant)),
        value,
    )
    .map(|(_, local)| local)
}

/// What gives the value of a statement the checker writes, in place of
/// the walk of its node.
pub(crate) type Walk<'a, 's> = &'a mut dyn FnMut(&mut Walking<'s>) -> Stopping<Typed>;

pub(crate) fn bind<'s>(
    check: &mut Walking<'s>,
    name: Option<Name>,
    declared: Option<Declared>,
    value: Node,
) -> Stopping<(u32, Value)> {
    bind_with(check, name, declared, value, None)
}

/// A statement that binds a value with no name, which `walk` gives: a
/// part the checker writes where the source writes another form, as a
/// write of a cell (`writes.rs`, `write`). `node` is where it is blamed.
pub(crate) fn bind_walked<'s>(
    check: &mut Walking<'s>,
    node: Node,
    walk: Walk<'_, 's>,
) -> Stopping<()> {
    bind_with(check, None, None, node, Some(walk)).map(|_| ())
}

/// As `bind_walked`, and the value of the binding.
pub(crate) fn bind_walked_value<'s>(
    check: &mut Walking<'s>,
    node: Node,
    walk: Walk<'_, 's>,
) -> Stopping<Value> {
    bind_with(check, None, None, node, Some(walk)).map(|(_, binding)| binding)
}

/// A binding by name whose whole value is a call of `alloca` where code
/// runs, `buffer = alloca(T = u8, count = n);`: the name is the local
/// with an address the call is (`cells.rs`, `frame_array`). Answers
/// whether the binding was one.
fn frame_array_bound<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Name,
    value: Node,
) -> Stopping<bool> {
    let Some((block, member, entries)) = crate::cells::called_frame_array(check, value)? else {
        return Ok(false);
    };
    let written = check.state.statement().text(name);
    let walk = crate::cells::frame_array_call(block, member, entries, value, None);
    crate::cells::frame_array(check, item, Some(written), walk)?;
    Ok(true)
}

/// A statement of the block in work that opens a local of a record or a
/// tuple into a name for each field, as `names` writes them, a field with
/// none written given none: the locals.
pub(crate) fn opened_statement<'s>(
    check: &mut Walking<'s>,
    whole: luminus_rules::Local,
    names: &[Option<&'s str>],
) -> Stopping<Vec<luminus_rules::Local>> {
    let count = names.len();
    let interned: Vec<Option<luminus_rules::terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.rules.name(name)))
        .collect();
    let mut writing = writing(check)?;
    writing.new_statement();
    writing.reserve(check, count);
    let mut bindings = Vec::with_capacity(count);
    let opened = (|| {
        let subject = check.subject();
        let part = check.variable(Fresh::NEW, whole)?;
        let part = luminus_checker_tokens::checked::inferred_here(check, part)?;
        bindings = check.open_statement(&mut writing.sequence, part, &subject, &interned)?;
        Ok::<_, Stop>(())
    })();
    let mut locals = Vec::with_capacity(count);
    for (binding, name) in bindings.into_iter().zip(names) {
        writing.entered(check, *name, binding);
        if let Value::Local(local) = binding {
            locals.push(local);
        }
    }
    luminus_checker_tokens::in_front::put(check, writing);
    opened?;
    Ok(locals)
}

fn bind_with<'s>(
    check: &mut Walking<'s>,
    name: Option<Name>,
    declared: Option<Declared>,
    value: Node,
    walk: Option<Walk<'_, 's>>,
) -> Stopping<(u32, Value)> {
    let (mark, constant, declared) = match declared {
        Some(Declared::Written(declared_type)) => {
            let (mark, constant, type_node) = marked_type(check, declared_type);
            (mark, constant, Some(Declared::Written(type_node)))
        }
        Some(Declared::Of(type_, constant)) => {
            (None, constant, Some(Declared::Of(type_, constant)))
        }
        None => (None, false, None),
    };
    // `name = constant e;` binds a constant as `name: constant T = e;`
    // does.
    let (constant, value) = match marking(check.state.statement(), value) {
        Marking::Constant(operand) => (true, operand),
        _ => (constant, value),
    };
    // Where nothing runs, `constant` changes nothing.
    let constant = constant && check.position_here().in_code();
    // The declared type is filled as at the end of a statement before
    // the value is read against it, as a signature is.
    let since = Since::begin(check);
    let declaring = check.bind_type(Fresh::NEW, mark, constant);
    let written = match declared {
        Some(Declared::Written(type_node)) => Some(written_type(check, type_node)?),
        Some(Declared::Of(type_, _)) => Some(check.written_typed(type_)?),
        None => None,
    };
    let binding = declaring.answer(check, written)?;
    settle_statement(check, since)?;
    check.statements_made += 1;
    let open = luminus_checker_tokens::in_front::OpenStatement(check.statements_made);
    check.push_frame(open);
    // A part that jumps out of itself, with the rest of its sequence
    // after it, is the entry of a label in front of the statement.
    let typed = match binding.expected() {
        _ if let Some(walk) = walk => walk(check),
        _ if crate::labels::jumps_out(check, value) => {
            crate::labels::label(check, value, binding.expected())
        }
        Some(expected) => check_against(check, value, expected),
        None => infer(check, value),
    };
    check.pop_frame::<luminus_checker_tokens::in_front::OpenStatement>()?;
    let typed = typed?;
    // The name is blamed where it is written.
    stand_at(check, name.map_or(at_node(value), at_name));
    let mut writing = writing(check)?;
    writing.in_statement.clear();
    writing.reserve(check, 1);
    let named = writing.written(check, name).and_then(|written| {
        let name = written.map(|written| check.rules.name(written));
        let valued = binding.answer(check, typed)?;
        let valued = luminus_checker_asking::unify::next(check, valued)?;
        let binding = valued.bound(check, &mut writing.sequence, name)?;
        Ok((writing.entered(check, written, binding), binding))
    });
    luminus_checker_tokens::in_front::put(check, writing);
    let (level, binding) = named?;
    luminus_checker_tokens::in_front::decided_late(check, binding)?;
    Ok((level, binding))
}

/// Gives the block in work a type, which the other branches of a
/// statement that takes a value apart give: the type expected of the
/// block, or one left to be found.
fn block_type(check: &mut Walking<'_>, writing: &mut Writing<'_>) -> Stopping<()> {
    check.sequence_type(&mut writing.sequence)?;
    Ok(())
}
