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
//! A statement whose value fails stands for what follows as a value of
//! the type it declares (`language/errors.md`, What a run reports): its
//! walk is taken back but what it said (`luminus_checker_state`,
//! `failing`), and its value is an unknown nothing fills
//! (`Purpose::Failed`), so the statements after it are checked against
//! its type, and what reads more of it waits on it to the end of the
//! definition, which fails with nothing more said (`ends.rs`, `finish`).
//! This is Lean's `exceptionToSorry`, the error logged and a synthetic
//! `sorry` of the type expected in place of the part, and rustc's
//! `ty::Error`, which nothing reports again; the unknown that waits is
//! the walk's own way to keep what cannot go on.
//!
//! The sequence of a block is held by the front while a statement's value
//! is walked (`front.rs`), and taken to add the statement once it is. A
//! binder of the block, or of the function or lambda whose body the
//! block is, that has a cell gets it where it is bound (`places.rs`).
//!
//! Time: O(1) for each statement beside the walk of its parts, and
//! O(log statements) for each name found while the block is checked_block;
//! a value that fails, what giving its walk up takes back.
//!
//! tidy(mentions_role): `Unit` and `Empty` as types, each taken by `as_expected` or the rule of a
//! type

use crate::construction::constructors::marked_type;
use crate::paths::path_end::{Closing, Leaves, leave};
use crate::places::operand::operand;
use crate::statement_end::ends::ended;
use crate::walk::entries::{check_against, infer, not_built, written_type};
use crate::walk::layer::Walking;
use luminus_checker_asking::unify::unknown_at;
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::{
    Answered as _, Reading as _, Refused, Stop, Stopping, name as at_name, node as at_node,
};
use luminus_checker_state::roles::role_mention;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_tokens::called::{no_value, refuted_body};
use luminus_checker_tokens::checked::{checked, stand_at};
use luminus_checker_tokens::in_front::{Front, Writing};
use luminus_checker_tokens::stages::settled_in_scope;
use luminus_diagnostics::{Code, Message};
use luminus_names::marks::{Marking, marking};
use luminus_names::names::Stands;
use luminus_names::role_table::Role;
use luminus_reduced::{
    Binding, Children, Declaring, Expression, FunctionWritten, Name, Node, PartWithEnds, Statement,
    StatementForm, TypeSource,
};
use luminus_rules::{Expected, Fresh, Shape, Typed, Value};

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
        && let Some(jump) = check.state.statement().statement(last).expression()
        && crate::loops::join_point::is_jump(check, jump)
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
    // The binders of the function or lambda whose body the block is that
    // have a cell get it at its head (`places.rs`).
    let owed = crate::places::place::body_binders(check, node);
    // What the first thread holds is in scope in the body of `main` from
    // its first statement (`root_module.rs`).
    let starts = crate::definitions::root_module::starts_here(check, node)?;
    if items.is_empty() && owed.is_empty() && !starts {
        // What the value leaves out is answered by a hypothesis while the
        // scope of the block stands; the rest waits for the statement
        // around the block.
        let depth = check.state.scope().len();
        return settled_in_scope(check, |check| {
            luminus_structures::setting::with(check, Lent(true), |check| {
                leave(check, node, value, Leaves::Block(depth), expected)
            })
        });
    }
    let depth = check.state.scope().len();
    // The block is a front: a part of a statement, or of its value, that
    // gives a new value is bound in it.
    let mut writing = Writing::new(check, items.len(), expected);
    writing.ends = crate::writes::ends_at(check, node);
    // A name the block binds to a module is bound to the end of the
    // block. A path that leaves the body of `main` leaves what `main` may
    // leave (`root_module.rs`, `left`).
    let (writing, walked) =
        luminus_checker_tokens::in_front::in_sequence(check, writing, |check| {
            let names = (
                luminus_checker_state::checker::NamesOfBlock,
                starts.then_some(crate::walk::layer::MainBody(Some(depth))),
            );
            luminus_structures::setting::with(check, names, |check| {
                statements_and_value(check, (node, depth), (items, owed), value)
            })
        })?;
    writing.finish(check, depth, walked?)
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
        let begun = check.statement_depth();
        statement_begins(check, begun, false);
        walked = ended(check, |check| {
            crate::places::place::binder_cells(check, node, &owed)
        })
        .map_err(|stop| luminus_checker_report::blame::blame_ended(check, stop, at_node(node)));
    }
    for item in items {
        if walked.answer().is_none() {
            break;
        }
        let first = check.state.scope().len();
        let begun = check.statement_depth();
        statement_begins(check, begun, false);
        walked = ended(check, |check| statement(check, item))
            // What lives for the statement, an access a fact thawed and
            // the cell of a value in no place, ends with it, as on a path
            // that leaves it before (`paths.rs`).
            .and_then(|()| crate::paths::path_end::close(check, item, first, Closing::Statement))
            .and_then(|()| crate::definitions::definition::members_end(check))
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
// tidy(waits stop_waits): a type not known yet is neither the unit nor another: the value of the
// block is checked against the type expected, which solves it or refuses (`language/syntax.md`,
// Blocks)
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

/// Whether the sequence in work is lent to a block with no statement of
/// its own (`Writing::lent`), for the extent of a walk
/// (`luminus_structures`, `setting.rs`).
struct Lent(bool);

impl<'s> luminus_structures::setting::Setting<Walking<'s>> for Lent {
    type Before = bool;

    fn put(self, check: &mut Walking<'s>, _: luminus_structures::setting::Bracket) -> bool {
        lend(check, self.0)
    }

    fn put_back(before: bool, check: &mut Walking<'s>, _: luminus_structures::setting::Bracket) {
        lend(check, before);
    }
}

/// Says whether the sequence in work is lent (`Lent`), and gives what
/// it said before.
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

/// Whether a value takes the type expected of it, where a `Unit` is
/// expected and it is asked whether it has one: a constructor and a hole
/// do, and a block and a `match` hand the type on to what they end in,
/// which is asked there. Any other is walked first and LUS2027 where it
/// is no `Unit`.
pub(crate) fn takes_its_type(check: &Walking<'_>, value: Node) -> bool {
    match check.state.statement().type_source(value) {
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
            if check.state.statement().expression(value).tuple().is_some()
                && check.waits_on(expected.type_())?.is_some() =>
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
            // An end of the type of the environment in force waits for
            // the environment to close, once the body is whole
            // (`environment.rs`).
            if let Some(on) = crate::functions::environment::awaited(check, expected.type_())? {
                let step = crate::walk::steps::Step::End { node, expected };
                return crate::walk::steps::postpone(
                    check,
                    step,
                    Some(expected),
                    on,
                    at_node(node),
                );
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
    Function(crate::definitions::local::Function),
    Value,
}

/// What a value a block binds by name is: a `type` is a member of its
/// own, and so is a function with a key where code runs, whose signature
/// is read here, once (`local.rs`).
fn bound_by_name(check: &mut Walking<'_>, value: Node) -> Stopping<ByName> {
    let statement = check.state.statement();
    let form = match marking(statement, value) {
        Marking::Type(_, operand) => operand,
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Kind(..)
        | Marking::Constant(_)
        | Marking::Holding { .. } => value,
    };
    let in_front = check
        .token_frames()
        .any::<luminus_checker_tokens::in_front::Front>();
    if statement.expression(form).inductive_type().is_some() {
        return Ok(match in_front {
            true => ByName::Type,
            false => ByName::Value,
        });
    }
    let function = match statement.expression(value).function() {
        Some(FunctionWritten::Function { .. }) => true,
        Some(FunctionWritten::Lambda { .. } | FunctionWritten::Type { .. }) | None => false,
    };
    if !check.position_here().in_code() || !in_front || !function {
        return Ok(ByName::Value);
    }
    crate::definitions::local::read(check, value).map(ByName::Function)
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
                Marking::Plain
                | Marking::Sort(..)
                | Marking::Kind(..)
                | Marking::Constant(_)
                | Marking::Holding { .. } => (None, value),
            };
            crate::definitions::local::type_(check, name, class, form)
        }
        ByName::Function(crate::definitions::local::Function::Member(signature)) => {
            crate::definitions::local::function(check, name, value, signature)
        }
        ByName::Function(crate::definitions::local::Function::InBody(signature)) => {
            let mut signature = Some(signature);
            let mut walk = |check: &mut Walking<'_>| {
                let signature = signature.take().ok_or(luminus_rules::Wrong::malformed())?;
                crate::functions::function::infer_function(check, value, signature.in_body())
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
    local: luminus_rules::Local,
) -> Stopping<()> {
    crate::writes::hiding(check, check.state.statement().text(name), local);
    if !crate::places::place::has_cell(check, name, local)? {
        return Ok(());
    }
    crate::places::cells::bind(check, item, name, local)
}

// tidy(forces_wait decided_for_the_block): how a binding by a pattern takes its value apart, read
// where the statement of its value ends (`language/syntax.md`, Unification; `match`, The scrutinee)
pub(crate) fn statement<'s>(check: &mut Walking<'s>, item: Node) -> Stopping<()> {
    let source = check.state.statement();
    if module_bound(check, item)? {
        return Ok(());
    }
    if let Some(bound) = binds_a_name(source, item) {
        return name_bound(check, item, bound);
    }
    let is_loop = |value| match source.expression(value).part_with_ends() {
        Some(PartWithEnds::Loop { .. }) => true,
        Some(PartWithEnds::Block { .. } | PartWithEnds::Match { .. }) | None => false,
    };
    match source.statement(item) {
        // A loop as a statement gives no value: its exits give none, and
        // a `break` with one is LUS2027 (`paths.rs`).
        StatementForm::Expression(value) if is_loop(value) => {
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
            let others = match exits {
                Some(exits) => crate::patterns::rows::branches(source, exits),
                None => Vec::new(),
            };
            match source.pattern(pattern).discards() && others.is_empty() {
                true => bind(check, None, None, value).map(|_| ()),
                false => {
                    // The binding is the `match` whose first row goes on
                    // with the rest of the block (`expression.rs`, `case_on`).
                    let walked =
                        crate::patterns::matches::scrutinee_walked(check, value, Some(pattern))?;
                    // How the binding takes its value apart is decided for
                    // the rest of the block: what its split reads is read
                    // where its statement ends.
                    let (type_, read) = (walked.get().0.type_(), walked.get().1);
                    luminus_checker_tokens::stages::decided_for_the_block(check, |check| {
                        match crate::patterns::rows::split_waits(
                            check,
                            type_,
                            read,
                            &others,
                            Some(pattern),
                        )? {
                            Some(on) => Err(luminus_checker_state::checker::waits(on)),
                            None => Ok(()),
                        }
                    })?;
                    crate::patterns::rows::in_block(check, |_, writing| {
                        writing.new_statement();
                        Ok(())
                    })?;
                    crate::patterns::matches::case_on(
                        check,
                        (item, value),
                        &others,
                        Some(pattern),
                        walked,
                        None,
                    )
                    .map(|_| ())
                }
            }
        }
        StatementForm::Write { name, steps, value } => {
            crate::writes::write(check, item, name, steps, value)
        }
        StatementForm::Definition { .. }
        | StatementForm::Declaration { .. }
        | StatementForm::External { .. }
        | StatementForm::Error => Err(not_built(
            check,
            item,
            "this statement in a block",
            "syntax.md#blocks",
        )),
    }
}

/// A statement that binds one name to a value, its declared type where it
/// writes one: a definition, or a binding by a bare name with no branch
/// after `else`. Both are one statement (`language/syntax.md`, Blocks).
fn binds_a_name(source: Statement<'_>, item: Node) -> Option<(Name, Option<Node>, Node)> {
    let form = source.statement(item);
    match form.declaring() {
        Some(Declaring::Definition {
            name,
            declared_type,
            value,
        }) => return Some((name, declared_type, value)),
        Some(Declaring::Declaration { .. } | Declaring::External { .. }) | None => {}
    }
    let binding = form.binding()?;
    if !binding
        .exits
        .is_none_or(|exits| crate::patterns::rows::branches(source, exits).is_empty())
    {
        return None;
    }
    source
        .pattern(binding.pattern)
        .bare()
        .map(|name| (name, None, binding.value))
}

/// The statement that binds one name: a `type` a block binds by name, and
/// a function with a key where code runs, is a member of its own
/// (`local.rs`); a declared type a start reads is that start's
/// (`starts.rs`); a call of `alloca` is the local with an address it is
/// (`frame_array_bound`); any other value is bound by `bind`.
fn name_bound<'s>(
    check: &mut Walking<'s>,
    item: Node,
    (name, declared, value): (Name, Option<Node>, Node),
) -> Stopping<()> {
    let Some(declared_type) = declared else {
        let by_name = bound_by_name(check, value)?;
        if !matches!(by_name, ByName::Value) {
            return member_or_function(check, item, (name, value), by_name);
        }
        if frame_array_bound(check, item, name, value)? {
            return Ok(());
        }
        let (_, binding) = bind(check, Some(name), None, value)?;
        return addressed(check, item, name, binding);
    };
    if crate::places::starts::is_start(check.state.statement(), value)
        && crate::places::starts::binding(check, item, name, declared_type, value)?
    {
        return Ok(());
    }
    let (_, binding) = bind(
        check,
        Some(name),
        Some(Declared::Written(declared_type)),
        value,
    )?;
    addressed(check, item, name, binding)
}

/// The value a pattern takes apart, inferred: where the pattern is a
/// tuple pattern and the value an operator or a call of the function of
/// an operation, its result and its equation, which the pattern names
/// (`language/values.md`, Hoisting). The pattern of a binding, and the
/// first row of a `match`, which is the pattern of the binding the
/// `match` stands for (`language/syntax.md`, Patterns in a binding).
pub(crate) fn taken_apart(check: &mut Walking<'_>, value: Node, pattern: Node) -> Stopping<Typed> {
    let source = check.state.statement();
    let tuple = source
        .pattern(pattern)
        .apart()
        .is_some_and(|(head, _)| head.is_tuple());
    match (tuple, source.expression(value)) {
        (true, Expression::Operation { operands, .. }) => {
            stand_at(check, at_node(value));
            crate::operators::operation::operation(
                check,
                value,
                operands,
                None,
                crate::operators::operation::Read::Whole,
            )
            .map_err(|stop| blame(check, stop, at_node(value)))
        }
        // And so on the function of an operation.
        (true, Expression::Operand { primary, postfixes }) => {
            let whole = crate::operators::operation::Read::Whole;
            operand(check, value, primary, postfixes, (whole, None))
        }
        _ => infer(check, value),
    }
}

/// A statement of a block that binds a module, a field of one, or names
/// by a pattern on a module: each name is bound, to the end of the
/// block, to what the path ends in, and the sequence gets no statement,
/// since a module has no term. Answers whether the statement was one.
fn module_bound<'s>(check: &mut Walking<'s>, item: Node) -> Stopping<bool> {
    let source = check.state.statement();
    let (pattern, value) = match binds_a_name(source, item) {
        Some((name, None, value)) => (Err(name), value),
        Some((_, Some(_), _)) => return Ok(false),
        None => {
            let Some(Binding {
                pattern,
                value,
                exits: None,
            }) = source.statement(item).binding()
            else {
                return Ok(false);
            };
            let Some(fields) = source.pattern(pattern).on_module() else {
                return Ok(false);
            };
            (Ok(fields), value)
        }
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
            crate::walk::entries::infer(check, value)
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

/// The type a statement that binds one name declares.
#[derive(Clone, Copy)]
pub(crate) enum Declared {
    /// As the source writes it.
    Written(Node),
    /// The type of the local a write hides, and whether that local is a
    /// constant, which the write keeps.
    Of(Value, bool),
    /// No type, and the class the value is held at where its class alone
    /// would not hold it so: a name a row of a `match` gives a place
    /// (`rows.rs`, `bind_place`).
    Held(luminus_rules::terms::Class),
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
) -> Stopping<luminus_rules::Local> {
    let begun = check.statement_depth();
    statement_begins(check, begun, true);
    let declared = type_.map(|type_| Declared::Of(type_, false));
    bind(check, None, declared, value).map(|(_, binding)| binding)
}

/// The statement of a write, `mutable name = value;`: a new local of the
/// name, of the type of the local it hides (`writes.rs`, `write`). Blocks
/// asks that the value be of that type (`language/syntax.md`, Blocks),
/// and a mismatch said at the value names it (`CheckAsked`).
pub(crate) fn bind_written(
    check: &mut Walking<'_>,
    name: Name,
    (type_, constant): (Value, bool),
    value: Node,
) -> Stopping<luminus_rules::Local> {
    let place = check.state.place(at_node(value));
    let asked = luminus_checker_state::checker::CheckAsked(Some((place, "syntax.md#blocks")));
    luminus_structures::setting::with(check, asked, |check| {
        bind(
            check,
            Some(name),
            Some(Declared::Of(type_, constant)),
            value,
        )
    })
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
) -> Stopping<(u32, luminus_rules::Local)> {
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
) -> Stopping<luminus_rules::Local> {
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
    let Some((block, member, entries)) = crate::places::cells::called_frame_array(check, value)?
    else {
        return Ok(false);
    };
    let written = check.state.statement().text(name);
    let walk = crate::places::cells::frame_array_call(block, member, entries, value, None);
    crate::places::cells::frame_array(check, item, Some(written), walk)?;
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
    crate::patterns::rows::in_block(check, |check, writing| {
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
            locals.push(binding);
        }
        opened?;
        Ok(locals)
    })
}

/// The rule of a statement that binds a value to a name, or to none:
/// the one way a name is bound to a value, whether the source writes
/// `name = e;`, a definition, or a row of a `match` that names a place
/// (`rows.rs`, `bind_place`). `walk` gives the value where the checker
/// walked it already, or writes it in place of the walk of `value`, the
/// node where it stands. The value is checked against the declared type,
/// or its type found is written back. The sequence is that of the front,
/// which stays one while the value is walked, so that a part of the value
/// is bound in front of the statement. The answer is the level of the
/// name, and the binding.
pub(crate) fn bind_with<'s>(
    check: &mut Walking<'s>,
    name: Option<Name>,
    declared: Option<Declared>,
    value: Node,
    walk: Option<Walk<'_, 's>>,
) -> Stopping<(u32, luminus_rules::Local)> {
    let (mark, constant, declared) = match declared {
        Some(Declared::Written(declared_type)) => {
            let (mark, constant, type_node) = marked_type(check, declared_type);
            (mark, constant, Some(Declared::Written(type_node)))
        }
        Some(Declared::Of(type_, constant)) => {
            (None, constant, Some(Declared::Of(type_, constant)))
        }
        Some(Declared::Held(mark)) => (Some(mark), false, None),
        None => (None, false, None),
    };
    // `name = constant e;` binds a constant as `name: constant T = e;`
    // does, where `e` is no type (`Typing::computes_no_type`).
    let (constant, computed, value) = match marking(check.state.statement(), value) {
        Marking::Constant(operand) => (true, Some(value), operand),
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Kind(..)
        | Marking::Type(..)
        | Marking::Holding { .. } => (constant, None, value),
    };
    // Where nothing runs, `constant` changes nothing.
    let constant = constant && check.position_here().in_code();
    // The declared type is filled as at the end of a statement before
    // the value is read against it, as a signature is.
    let binding = ended(check, |check| {
        let declaring = check.bind_type(Fresh::NEW, mark, constant);
        let written = match declared {
            Some(Declared::Written(type_node)) => Some(written_type(check, type_node)?),
            Some(Declared::Of(type_, _)) => Some(check.written_typed(type_)?),
            Some(Declared::Held(_)) | None => None,
        };
        Ok(declaring.answer(check, written)?)
    })?;
    check.statements_made += 1;
    let open = luminus_checker_tokens::in_front::OpenStatement(check.statements_made);
    // A part that jumps out of itself, with the rest of its sequence
    // after it, is the entry of a label in front of the statement.
    // A value that fails is taken back but what it said, and stands as
    // a value of the type declared (`failed`).
    let expected = binding.expected();
    let walked = luminus_checker_state::checker::failing(check, |check| {
        let (_, typed) =
            luminus_checker_tokens::layer::framed(check, open, |check| match expected {
                _ if let Some(walk) = walk => walk(check),
                _ if crate::paths::labels::jumps_out(check, value) => {
                    crate::paths::labels::label(check, value, expected)
                }
                Some(expected) => check_against(check, value, expected),
                None => infer(check, value),
            })?;
        typed.map_err(|stop| blame(check, stop, at_node(value)))
    })?;
    let typed = match walked {
        Ok(typed) => {
            if let Some(computed) = computed {
                stand_at(check, at_node(computed));
                check.computes_no_type(typed.type_())?;
            }
            typed
        }
        Err(walk_failed) => failed(check, expected, value, walk_failed)?,
    };
    // The name is blamed where it is written.
    stand_at(check, name.map_or(at_node(value), at_name));
    let (level, binding) = crate::patterns::rows::in_block(check, |check, writing| {
        writing.in_statement.clear();
        writing.reserve(check, 1);
        writing.written(check, name).and_then(|written| {
            let name = written.map(|written| check.rules.name(written));
            let valued = binding.answer(check, typed)?;
            let valued = luminus_checker_asking::unify::next(check, valued)?;
            let binding = valued.bound(check, &mut writing.sequence, name)?;
            Ok((writing.entered(check, written, binding), binding))
        })
    })?;
    luminus_checker_tokens::in_front::decided_late(check, binding)?;
    Ok((level, binding))
}

/// What stands for the value of a statement whose walk failed
/// (`language/errors.md`, What a run reports): an unknown nothing fills,
/// of the type the statement declares, or of a type that is another
/// where it declares none (`Purpose::Failed`). The statements after it
/// are checked against that type, and what reads more of it waits on it
/// to the end, which says nothing of it.
fn failed(
    check: &mut Walking<'_>,
    expected: Option<Expected>,
    value: Node,
    failed: luminus_checker_state::checker::Failed,
) -> Stopping<Typed> {
    let expected = match expected {
        Some(expected) => expected,
        None => {
            let (unknown, type_) = check.type_hole()?;
            let place = check.state.place(at_node(value));
            let entry = luminus_checker_state::checker::unknowns(check).entry_mut(unknown);
            (entry.role, entry.place) = (Purpose::Failed(failed), place);
            check.as_expected(&type_)?
        }
    };
    let (_, typed) = unknown_at(check, expected, at_node(value), Purpose::Failed(failed))?;
    Ok(typed)
}
