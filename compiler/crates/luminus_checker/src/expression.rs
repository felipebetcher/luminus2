//! The walk over an expression of the source.
//!
//! `infer` gives the term of an expression and its type; `check_against`
//! gives its term where its type is expected. Neither holds a rule: each
//! form asks the rule for it (`luminus_rules`, `forms.rs`)
//! and gives the rule the type of each part by walking that part here,
//! writing its term on the way. What a rule refuses is blamed on the node
//! of the form that asked it.
//!
//! The entries of a call, of a constructor, of a tuple, of a lambda and
//! of a pattern are read in one place (`call.rs`), and a binder they
//! leave out is an unknown that the end of its statement fills
//! (`luminus_checker_asking`, `unify.rs`). A step that reads the head of a type that is not known
//! yet, a lambda, a constructor or a tuple against the type expected, a
//! field, a call or a `match` on a value, is kept and taken up when the
//! type is (`steps.rs`): it asks first whether the type waits, so it is
//! entered again from its start with nothing walked.
//!
//! A part that a rule looks at or gives to a binder, and that gives a new
//! value, is bound in front of the statement in work (`front.rs`). A term written
//! before such a name is bound is raised by the writer where it is used
//! (`luminus_rules`, `Writing::raise`). A function given whole as a field
//! of a record in the value of a top-level definition is written as a
//! member of the block (`lifted`).
//!
//! The walk says where each node stands (`Check::at`) before the rule
//! that reads it, and announces as a subject what it walks before the
//! rule that takes it: the function of a call, a value a field is read
//! of, a scrutinee, a value a pattern opens. The rules count the uses
//! from that (`luminus_rules`, `log.rs`), and `usage.rs` writes what
//! they refuse.
//!
//! A `match` whose scrutinee is fields of records from a variable with no
//! value opens each record on the way in front of its statement and is the
//! `match` on the last name, so a path is refined as it stands
//! (`refined_path`; `language/syntax.md`, Refinement).
//!
//! The fields, indices and `.dereference` after a primary are a path,
//! read as one place (`places.rs`): `.pointer`, a call and the end of the
//! operand each take the place as it stands. A read of a cell is
//! `read(at = p)` or `move_out(at = p)` by the class of what `p` points
//! to, bound in front and opened, its equation `same` taken apart so that
//! the value read is the content (`read_at`, `luminus_checker_tokens::in_front::taken_apart`). Each
//! leaves the access out for the search.
//!
//! A `T` where a `Content(T)` is expected is its `.Initialized`: a
//! constructor or a literal is walked at `T` and a name or a call whose
//! type is `T` is wrapped (`initialized`).
//!
//! The forms with a module of their own: a block and its statements
//! (`statements.rs`), a function and a lambda (`functions.rs`), the
//! binders of a signature (`signatures.rs`), a tuple (`tuples.rs`), a
//! constructor (`constructors.rs`), casts and equal types (`casts.rs`),
//! and a path (`places.rs`). A field path reads through any constructor a
//! field that is copied, and is LUS4022 for one used once (`taken_out`).
//!
//! **Not built yet.** `not_built` is the one error of a form the compiler
//! does not build: LUS9004, with the section of its rule. The
//! forms it is raised for here are `constant` in a part whose type was
//! found late, a step after the address of a constant, and the forms
//! after these that no rule takes. A part whose walk waited
//! on an unknown and then gives a new value has no statement to be bound
//! in front of (LUS2002). A name of a binder standing unapplied is checked
//! as it stands. A term in a message is not written: a mismatch says no
//! more than its code and its place, and a definition is not yet printed
//! behind its module.
//!
//! Time: one visit for each node, each O(1) beside the rule it asks and,
//! where a type is written back, its quote. The walk nests as the source
//! nests, on a stack that grows (`Check::nested`), and not as the
//! statements of a block follow one another.

use luminus_checker_asking::operands::Operand;
use luminus_checker_state::checker::{Answered as _, Reading as _};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::Nesting;

use luminus_reduced::{Children, Expression, Name, Node, Postfix};
use luminus_rules::terms::{Kind, Member, Read, Target};
use luminus_rules::{
    AwaitedBody, AwaitedSignature, Expected, Fresh, Refusal, Shape, Subject, Typed, Value,
};

use crate::call::{Callee, Entries, One, argument, hole, read_entries};
use crate::casts::transport;
use crate::constructors::{construct, construct_numbered, former_applied};
use crate::ends::Settled;
use crate::front::{self, named};
use crate::functions::{Awaited, Before, function, lambda};
use crate::layer::Walking;
use crate::places::{Place, Root, Step as PlaceStep};
use crate::statements::block;
use crate::steps::Step;
use crate::steps::postpone;
use crate::tuples::{tuple, tuple_of_its_fields, tuple_type};
use luminus_checker_report::blame::{blame, text};
use luminus_checker_report::printer::{constructor_field_signs, field_signs};
use luminus_checker_state::checker::{Stop, Stopping, name as at_name, node as at_node};
use luminus_checker_state::resolve::{Resolved, bare, close_in_scope, resolve, untyped};
use luminus_checker_state::roles::own;
use luminus_checker_tokens::called::Which;
use luminus_checker_tokens::called::{entries_left_out, fill_and_call, operand_answer};
use luminus_checker_tokens::checked::Answer;
use luminus_checker_tokens::checked::{checked, sort, stand_at, unknown_type, with_its_type};
use luminus_names::marks::{Marking, marking};
use luminus_names::names::Stands;
use luminus_names::role_table::Role;

/// The error of a form the compiler does not build yet (LUS9004), with
/// the section of `language/` that states its rule, as `file.md#anchor`
/// (`luminus_cli/tests/structure.rs` reads each against the headings).
pub(crate) fn not_built(
    check: &mut Walking<'_>,
    node: Node,
    what: &'static str,
    section: &'static str,
) -> Stop {
    check.state.error(
        Code::NotBuiltYet,
        at_node(node),
        Message::new("the compiler does not build {what} yet ({section})")
            .with("what", text(what))
            .with("section", text(section)),
    )
}

/// A type left to be found, as the type a part is checked against.
pub(crate) fn unknown_expected(check: &mut Walking<'_>, node: Node) -> Stopping<Expected> {
    let typed = unknown_type(check, at_node(node))?;
    Ok(check.as_expected(&typed)?)
}

/// An expression, typed.
pub(crate) fn infer<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<Typed> {
    stand_at(check, at_node(node));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            let mark = luminus_checker_state::unknowns::woken_so_far(check);
            let typed = infer_form(check, node)?;
            crate::steps::part_ends(check, mark)?;
            Ok(typed)
        })
    })
    .map_err(|stop| blame(check, stop, at_node(node)))
}

/// A `function` a block binds by name, whose signature was read where
/// the statement began (`local.rs`), walked as `infer` walks it.
pub(crate) fn infer_function<'s>(
    check: &mut Walking<'s>,
    node: Node,
    signature: crate::functions::Signature,
) -> Stopping<Typed> {
    stand_at(check, at_node(node));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            crate::functions::function_read(check, node, (Before::Nothing, None), signature)
                .map(|written| written.typed)
        })
    })
    .map_err(|stop| blame(check, stop, at_node(node)))
}

/// An expression typed at the type expected.
pub(crate) fn check_against<'s>(
    check: &mut Walking<'s>,
    node: Node,
    expected: Expected,
) -> Stopping<Typed> {
    stand_at(check, at_node(node));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            let mark = luminus_checker_state::unknowns::woken_so_far(check);
            let typed = check_form(check, node, expected)?;
            crate::steps::part_ends(check, mark)?;
            Ok(typed)
        })
    })
    .map_err(|stop| blame(check, stop, at_node(node)))
}

/// The term of an expression that stands where a type is written, and the
/// type of that term, which its rule asks to be a sort. A `_` there is a
/// type left to be found.
pub(crate) fn written_type(check: &mut Walking<'_>, node: Node) -> Stopping<Typed> {
    if let Expression::Hole = check.state.statement().expression(node) {
        stand_at(check, at_node(node));
        return unknown_type(check, at_node(node));
    }
    // A `type` that leaves a value parameter out is the type of some
    // value of it.
    if let Some(some) = crate::some::formed(check, node)? {
        return Ok(some);
    }
    type_form(check, node)
}

/// An expression where a type is written, with the type of its term.
pub(crate) fn type_form(check: &mut Walking<'_>, node: Node) -> Stopping<Typed> {
    // A tuple of values is no type (`language/syntax.md`, Tuple types).
    if let Expression::Tuple { .. } = check.state.statement().expression(node) {
        return Err(check.state.error_found_by(
            Code::TupleValueWhereTypeIsExpected,
            "syntax.md#tuple-types",
            at_node(node),
            Message::new("a field of a tuple type is `name: type`"),
        ));
    }
    // A comparison where a type is written is its proposition.
    if let Expression::Operation {
        level: luminus_reduced::Level::Comparison,
        operands,
    } = check.state.statement().expression(node)
    {
        stand_at(check, at_node(node));
        let written = check
            .nested(|check| {
                crate::operators::operation(
                    check,
                    node,
                    operands,
                    None,
                    crate::operators::Read::Type,
                )
            })
            .map_err(|stop| blame(check, stop, at_node(node)));
        return written;
    }
    infer(check, node)
}

fn infer_form<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<Typed> {
    let statement = check.state.statement();
    match statement.expression(node) {
        Expression::Operand { primary, postfixes } => operand(
            check,
            node,
            primary,
            postfixes,
            crate::operators::Read::Value,
        ),
        Expression::Name(name) => mention(check, node, name),
        Expression::Sort => sort(check, None, false),
        Expression::Marked { .. } if matches!(marking(statement, node), Marking::Sort(..)) => {
            let Marking::Sort(class, lowest, _) = marking(statement, node) else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            sort(check, class, lowest)
        }
        Expression::TupleType { binders } => {
            let binders: Vec<Node> = binders.collect();
            tuple_type(check, &binders)
        }
        Expression::SelfType if check.statement_walk.self_closed().is_some() => {
            let subject = check.subject();
            crate::local::self_called(check, node, None, subject)
        }
        Expression::SelfType if check.state.self_type().is_some() => {
            let former = check
                .state
                .self_type()
                .ok_or(luminus_rules::Wrong::malformed())?;
            own(check, former)
        }
        Expression::SelfValue if crate::loops::self_join(check).is_some() => {
            let join = crate::loops::self_join(check).ok_or(luminus_rules::Wrong::malformed())?;
            Ok(check.variable(Fresh::NEW, join)?)
        }
        Expression::SelfValue if check.statement_walk.self_value_closed().is_some() => {
            let (member, closed) = self_with_closed(check)?;
            let subject = check.subject();
            crate::local::member_at(check, node, (member, &closed), None, subject)
        }
        Expression::SelfValue if check.state.self_value().is_some() => {
            let member = check
                .state
                .self_value()
                .ok_or(luminus_rules::Wrong::malformed())?;
            crate::root_module::named_inside(check, member, at_node(node));
            own(check, member)
        }
        Expression::Literal { .. }
        | Expression::Hole
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => infer_other(check, node),
    }
}

/// The member `self` names inside a function a block binds that is a
/// member of its own, with the binders it is applied to first.
fn self_with_closed(
    check: &Walking<'_>,
) -> Stopping<(Member, Vec<luminus_checker_asking::function_drivers::Item>)> {
    check
        .state
        .self_value()
        .zip(check.statement_walk.self_value_closed().cloned())
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// A mark that changes a class, out of the head of the type of a binder
/// or of a field of a result tuple (LUS2018).
fn holding_out_of_place(
    check: &mut Walking<'_>,
    node: Node,
) -> luminus_checker_state::checker::Stop {
    check.state.error_found_by(
                Code::MarkDoesNotFit,
                "theory.md#where-marks-are-written",
                at_node(node),
                Message::new(
                    "a mark that changes a class stands at the head of the type of a binder or of a field of a result tuple",
                ),
            )
}

/// The other forms of `infer_form`, apart so that the frame of that walk
/// holds none of them.
#[inline(never)]
fn infer_other<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<Typed> {
    let statement = check.state.statement();
    match statement.expression(node) {
        Expression::Marked { .. } => match marking(statement, node) {
            Marking::Kind(kind, function_node) => function(
                check,
                function_node,
                Some(kind),
                Before::Nothing,
                Awaited::default(),
            )
            .map(|written| written.typed),
            Marking::Constant(operand) => computed(check, node, operand, None),
            // A `type` that nothing binds, marked with its class.
            Marking::Type(class, operand) => {
                crate::local::unbound_type(check, Some(class), operand)
            }
            // A mark that changes nothing is the type it stands on.
            Marking::Holding {
                class,
                constant: false,
                operand,
            } => {
                let typed = match statement.expression(operand) {
                    Expression::Hole => written_type(check, operand)?,
                    Expression::Name(_)
                    | Expression::Literal { .. }
                    | Expression::Sort
                    | Expression::SelfValue
                    | Expression::SelfType
                    | Expression::Constructor { .. }
                    | Expression::Marked { .. }
                    | Expression::Operand { .. }
                    | Expression::TupleType { .. }
                    | Expression::Tuple { .. }
                    | Expression::List { .. }
                    | Expression::Array { .. }
                    | Expression::Block { .. }
                    | Expression::Type { .. }
                    | Expression::Function { .. }
                    | Expression::FunctionType { .. }
                    | Expression::Lambda { .. }
                    | Expression::Match { .. }
                    | Expression::Loop { .. }
                    | Expression::Operation { .. }
                    | Expression::Error => infer(check, operand)?,
                };
                if !matches!(check.weak_head(typed.type_())?, Value::Sort(..)) {
                    return Err(holding_out_of_place(check, node));
                }
                let type_ = check.value(&typed)?;
                stand_at(check, at_node(node));
                check.mark_inside(class, type_)?;
                Ok(typed)
            }
            Marking::Holding { .. } => Err(holding_out_of_place(check, node)),
            Marking::Plain | Marking::Sort(..) => Err(luminus_rules::Wrong::malformed().into()),
        },
        Expression::Hole => hole(check, node, None),
        Expression::Type { .. } => crate::local::unbound_type(check, None, node),
        // `Self` names a `type` and `self` a function only in its body.
        Expression::SelfType => Err(check.state.error_found_by(
            Code::UnknownName,
            "syntax.md#modules-and-visibility",
            at_node(node),
            Message::new("no `Self` is in scope here: it names a `type` in its body"),
        )),
        Expression::SelfValue => Err(check.state.error_found_by(
            Code::UnknownName,
            "syntax.md#modules-and-visibility",
            at_node(node),
            Message::new("no `self` is in scope here: it names a function in its body"),
        )),
        Expression::Function { .. } | Expression::FunctionType { .. } => {
            function(check, node, None, Before::Nothing, Awaited::default())
                .map(|written| written.typed)
        }
        Expression::Match {
            scrutinee,
            branches,
        } => {
            let motive = unknown_expected(check, node)?;
            let writes =
                crate::writes::writing_part(check, node, (Some(motive), true), |check, asked| {
                    match_(check, node, scrutinee, branches, asked)
                })?;
            match writes {
                Some(typed) => Ok(typed),
                None => match_(check, node, scrutinee, branches, motive),
            }
        }
        Expression::Block { items, has_value } => {
            let writes = crate::writes::writing_part(check, node, (None, true), |check, asked| {
                block(check, node, items, has_value, Some(asked))
            })?;
            match writes {
                Some(typed) => Ok(typed),
                None => block(check, node, items, has_value, None),
            }
        }
        Expression::Tuple { entries } => tuple_of_its_fields(check, node, entries),
        Expression::Literal { kind, literal } => {
            crate::literals::literal(check, node, (kind, literal), None)
        }
        Expression::Operation { operands, .. } => {
            crate::operators::operation(check, node, operands, None, crate::operators::Read::Value)
        }
        Expression::Array { item, count } => crate::literals::repeated(check, node, item, count),
        // A list has no type of its own: it waits for the one expected
        // of it.
        Expression::List { .. } => {
            let expected = unknown_expected(check, node)?;
            check_against(check, node, expected)
        }
        // `function () { body }` where nothing is expected is a function
        // with no value (`language/syntax.md`, Functions).
        Expression::Lambda { parameters, .. } if parameters.is_empty() => {
            function(check, node, None, Before::Nothing, Awaited::default())
                .map(|written| written.typed)
        }
        Expression::Lambda { .. } => Err(check.state.error_found_by(
            Code::CannotInfer,
            "syntax.md#application",
            at_node(node),
            Message::new("nothing gives the type of this function: write the types of its binders"),
        )),
        Expression::Loop {
            name,
            invariants,
            unbounded,
            body,
        } => crate::loops::loop_(check, node, (name, invariants, unbounded, body), None),
        Expression::Constructor { .. } => Err(check.state.error(
            Code::ConstructorWithoutType,
            at_node(node),
            Message::new(""),
        )),
        Expression::Name(_)
        | Expression::Sort
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Error => Err(not_built(check, node, "this form", "syntax.md#grammar")),
    }
}

/// The function a member's value is (`function`, under its mark, a
/// `function` written with its body or a lambda) against the type the
/// member declares, walked as `check_form` walks it, with its rules given
/// the body the member awaits and, where it writes its signature, the
/// signature (`luminus_rules`, `AwaitedBody`, `AwaitedSignature`). A
/// type a member declares leaves nothing open, so the walk waits on
/// nothing.
/// The type a member declares where it is a function type as written
/// (`function` with no body, under its mark), walked as `infer` walks it,
/// with its rule given the signature of the member in work
/// (`luminus_rules`, `AwaitedSignature`).
pub(crate) fn own_signature(
    check: &mut Walking<'_>,
    (value, function): (Node, Node),
    awaited: AwaitedSignature,
) -> Stopping<Typed> {
    stand_at(check, at_node(value));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            let kind = match marking(check.state.statement(), value) {
                Marking::Kind(kind, _) => Some(kind),
                Marking::Plain
                | Marking::Sort(..)
                | Marking::Type(..)
                | Marking::Constant(_)
                | Marking::Holding { .. } => None,
            };
            let awaited = Awaited {
                body: None,
                signature: Some(awaited),
            };
            self::function(check, function, kind, Before::Nothing, awaited)
                .map(|written| written.typed)
        })
    })
    .map_err(|stop| blame(check, stop, at_node(value)))
}

pub(crate) fn own_body<'s>(
    check: &mut Walking<'s>,
    (value, function): (Node, Node),
    expected: Expected,
    awaited: Awaited,
) -> Stopping<Typed> {
    stand_at(check, at_node(value));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            let statement = check.state.statement();
            match (marking(statement, value), statement.expression(function)) {
                // As `infer_other` walks a function under its kind.
                (Marking::Kind(kind, _), _) => {
                    let kind = Some(kind);
                    let written = self::function(check, function, kind, Before::Nothing, awaited)?;
                    checked(check, value, written.typed, expected)
                }
                // A lambda writes no signature.
                (_, Expression::Lambda { parameters, body }) => {
                    lambda(check, function, (parameters, body), expected, awaited.body)
                }
                (_, Expression::Function { .. }) => {
                    let kind = expected_kind(check, expected)?;
                    let before = Before::Expected(expected.type_());
                    let written = self::function(check, function, kind, before, awaited)?;
                    checked(check, value, written.typed, expected)
                }
                _ => Err(luminus_rules::Wrong::malformed().into()),
            }
        })
    })
    .map_err(|stop| blame(check, stop, at_node(value)))
}

fn check_form<'s>(check: &mut Walking<'s>, node: Node, expected: Expected) -> Stopping<Typed> {
    let statement = check.state.statement();
    // A lambda, a constructor and a tuple read the type expected of them:
    // where it waits on an unknown, so does their walk.
    let takes_its_type = match statement.expression(node) {
        Expression::Lambda { .. }
        | Expression::Constructor { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. } => true,
        Expression::Operand { primary, .. } => matches!(
            statement.expression(primary),
            Expression::Constructor { .. }
        ),
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Marked { .. }
        | Expression::TupleType { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => false,
    };
    if takes_its_type && let Some(on) = check.waits_on(expected.type_())? {
        let step = Step::Check { node, expected };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    // A lambda whose binder is of a type not known yet waits for what its
    // statement fixes, and is walked at its end whatever is left open
    // (`functions.rs`, The environment of a lambda).
    if let Expression::Lambda { .. } = statement.expression(node)
        && let Some(on) = crate::functions::open_binder(check, expected)?
    {
        let step = Step::Check { node, expected };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    if let Some(member) = named_member(check, node)?
        && let Some(typed) = unapplied(check, node, member, expected)?
    {
        return Ok(typed);
    }
    if let Some(typed) = initialized(check, node, expected)? {
        return Ok(typed);
    }
    // A bare former where a type is expected is the type of some value
    // of it (`language/syntax.md`, Some value of a type).
    if luminus_checker_asking::shapes::kind(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        expected.type_(),
    )? == luminus_checker_asking::shapes::Kind::Sort
        && let Some(some) = crate::some::formed(check, node)?
    {
        stand_at(check, at_node(node));
        return checked(check, node, some, expected);
    }
    match statement.expression(node) {
        Expression::Lambda { parameters, body } => {
            walked_lambda(check, node, parameters, body, expected)
        }
        Expression::Function { .. } if lifts(check) => {
            lifted_function(check, node, node, None, expected)
        }
        Expression::Marked { .. }
            if lifts(check)
                && matches!(
                    marking(statement, node),
                    Marking::Kind(_, function_node)
                        if matches!(statement.expression(function_node), Expression::Function { .. })
                ) =>
        {
            let Marking::Kind(kind, function_node) = marking(statement, node) else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            lifted_function(check, node, function_node, Some(kind), expected)
        }
        // A function with its binders written and no kind written is of
        // the kind of the type expected, as a lambda is, whether it writes
        // `->` or not (`language/theory.md`, Three kinds of function).
        Expression::Function { .. } => {
            let kind = expected_kind(check, expected)?;
            let written = function(
                check,
                node,
                kind,
                Before::Expected(expected.type_()),
                Awaited::default(),
            )?;
            checked(check, node, written.typed, expected)
        }
        Expression::Constructor { name } => {
            construct(check, node, expected, Which::Name(name), None)
        }
        Expression::Operand { primary, .. }
            if matches!(
                statement.expression(primary),
                Expression::Constructor { .. }
            ) =>
        {
            construct_called(check, node, expected)
        }
        Expression::Match {
            scrutinee,
            branches,
        } => {
            let writes = crate::writes::writing_part(
                check,
                node,
                (Some(expected), true),
                |check, asked| match_(check, node, scrutinee, branches, asked),
            )?;
            match writes {
                Some(typed) => Ok(typed),
                None => match_(check, node, scrutinee, branches, expected),
            }
        }
        Expression::Hole => hole(check, node, Some(expected)),
        Expression::Block { items, has_value } => {
            let writes = crate::writes::writing_part(
                check,
                node,
                (Some(expected), true),
                |check, asked| block(check, node, items, has_value, Some(asked)),
            )?;
            match writes {
                Some(typed) => Ok(typed),
                None => block(check, node, items, has_value, Some(expected)),
            }
        }
        Expression::Loop {
            name,
            invariants,
            unbounded,
            body,
        } => crate::loops::loop_(
            check,
            node,
            (name, invariants, unbounded, body),
            Some(expected),
        ),
        Expression::Tuple { entries } => tuple(check, node, entries, expected),
        // A tuple type is a type: where the type expected is no sort, a
        // value is asked (`language/syntax.md`, Tuple types).
        Expression::TupleType { .. } if !may_be_sort(check, expected.type_())? => {
            Err(check.state.error(
                Code::TupleTypeWhereValueIsExpected,
                at_node(node),
                Message::new("a value of the type expected is asked here"),
            ))
        }
        Expression::Literal { kind, literal } if crate::literals::takes_the_type_expected(kind) => {
            crate::literals::literal(check, node, (kind, literal), Some(expected))
        }
        Expression::List { items } => {
            let listed = crate::literals::VectorItems::Listed(items.collect());
            if let Some(vector) = crate::literals::vector(check, node, listed, expected)? {
                return Ok(vector);
            }
            match crate::arrays::list(check, node, items, expected)? {
                Some(array) => Ok(array),
                None => crate::literals::list(check, items, expected),
            }
        }
        Expression::Array { item, count } => {
            let repeated = crate::literals::VectorItems::Repeated { item, count };
            if let Some(vector) = crate::literals::vector(check, node, repeated, expected)? {
                return Ok(vector);
            }
            match crate::arrays::repeated(check, node, item, count, expected)? {
                Some(array) => Ok(array),
                None => check_inferred(check, node, expected),
            }
        }
        Expression::Operation { operands, .. } => crate::operators::operation(
            check,
            node,
            operands,
            Some(expected),
            crate::operators::Read::Value,
        ),
        Expression::Marked { .. } if matches!(marking(statement, node), Marking::Constant(_)) => {
            computed(
                check,
                node,
                marking(statement, node).operand(node),
                Some(expected),
            )
        }
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Type { .. }
        | Expression::FunctionType { .. }
        | Expression::Error => check_inferred(check, node, expected),
    }
}

/// The member a name or a path stands for, read with nothing written;
/// none for a binder, a member of the block in work and any other form.
fn named_member<'s>(
    check: &mut Walking<'s>,
    node: Node,
) -> Stopping<Option<(&'s std::sync::Arc<luminus_rules::terms::Block>, Member)>> {
    let statement = check.state.statement();
    let (head, postfixes) = match statement.expression(node) {
        Expression::Name(head) => (head, None),
        Expression::Operand { primary, postfixes } => match statement.expression(primary) {
            Expression::Name(head) => (head, Some(postfixes)),
            Expression::Literal { .. }
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
            | Expression::Marked { .. }
            | Expression::Operand { .. }
            | Expression::TupleType { .. }
            | Expression::Tuple { .. }
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Block { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::FunctionType { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => return Ok(None),
        },
        Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => return Ok(None),
    };
    let Some(postfixes) = postfixes else {
        let run = &mut check.below.state;
        let written = run.statement().text(head);
        return Ok(luminus_checker_state::resolve::member_named(run, written));
    };
    let mut fields = Vec::new();
    for postfix in postfixes {
        match statement.postfix(postfix) {
            Postfix::Field(name) => fields.push(name),
            Postfix::Call(_)
            | Postfix::Dereference
            | Postfix::Pointer
            | Postfix::Break
            | Postfix::Index(_)
            | Postfix::Constructor
            | Postfix::Error => return Ok(None),
        }
    }
    Ok(
        match luminus_checker_state::resolve::path(check, head, &fields)? {
            Some((Stands::Member(block, member), taken)) if taken == fields.len() => {
                Some((block, *member))
            }
            _ => None,
        },
    )
}

/// A name of a function standing unapplied where a function is expected
/// (`language/values.md`, A name standing unapplied): the lambda over
/// the binders of the type expected that calls it with each it writes,
/// by position, its binders that write a default found as at any call,
/// and gives back what the call gives at the result expected
/// (`given_back`). The
/// function of an operation of the prelude whose operands are of a
/// number of the table is the definition the table gives there
/// (`Accessible(Less, m)` with `m: Natural` is
/// `Accessible(NaturalLess, m)`), and waits where the type of its first
/// operand does. None where the name is checked as any other: its type
/// writes no default, or no function is expected.
///
/// Time: O(the binders of the type expected), beside the call.
pub(crate) fn unapplied<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (block, member): (&'s std::sync::Arc<luminus_rules::terms::Block>, Member),
    expected: Expected,
) -> Stopping<Option<Typed>> {
    let wanted = expected.type_();
    if check.waits_on(wanted)?.is_some()
        || !matches!(check.weak_head(wanted)?, Value::FunctionType(_))
    {
        return Ok(None);
    }
    let telescope = check.telescope(wanted)?;
    let mut signs = check.signature(&telescope)?;
    signs.drain(..telescope.given() as usize);
    // The function the name stands for at the type of the operands.
    let mut callee = (block, member);
    let mut redirected = false;
    if let Some(operation) =
        luminus_checker_state::operations::operation_of_member(&mut check.state, block, member)
        && !signs.is_empty()
    {
        let first = check.parameter(&telescope)?;
        if let Some(on) = check.waits_on(first)? {
            let step = Step::Check { node, expected };
            return postpone(check, step, Some(expected), on, at_node(node)).map(Some);
        }
        if let Some(found) = crate::operators::at_number(check, operation, first)? {
            callee = found;
            redirected = true;
        }
    }
    let (block, member) = callee;
    // A function whose type fits the type expected as it stands is the
    // name itself; any other is called by the lambda.
    let target = check.rules.import(block, member);
    let declared = check.declared_type_of(target)?;
    if !matches!(check.weak_head(declared)?, Value::FunctionType(_)) {
        return Ok(None);
    }
    // Whether it fits is read, and what fitting did is taken back.
    let fits = match luminus_checker_state::checker::attempt(check, |check| {
        Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp(
            luminus_checker_asking::unify::fit(check, declared, wanted),
        ))
    })? {
        luminus_checker_state::checker::Tried::GivenUp(fits) => fits,
        luminus_checker_state::checker::Tried::Kept(()) => Ok(()),
    };
    // A function of another kind than the one expected is no function
    // of the type expected, called or not.
    let own = check.telescope(declared)?;
    let one = check.telescope_kind(&own).refused_as_none()?;
    let other = check.telescope_kind(&telescope).refused_as_none()?;
    let same_kind = one.is_some() && one == other;
    if !matches!(fits, Err(Refusal::Wrong(_) | Refusal::Differs(..))) || !same_kind {
        if !redirected {
            return Ok(None);
        }
        let function = luminus_checker_state::resolve::member(check, block, member)?;
        stand_at(check, at_node(node));
        return checked(check, node, function, expected).map(Some);
    }
    // The lambda over the binders of the type expected, which calls the
    // function: it states no kind, and takes that of the type expected.
    let depth = check.state.scope().len();
    let lambda = luminus_checker_asking::function_drivers::function_driven(
        check,
        (expected, None),
        None,
        signs.len(),
        |_, _| None,
        |check, _, local, mark| {
            check.state.enter_marked(None, local, mark);
            stand_at(check, at_node(node));
        },
        |check, _, result| {
            // Its binders are the entries of the scope from `depth` on.
            let locals: Vec<Value> = check.state.scope()[depth..]
                .iter()
                .map(|entry| entry.local)
                .collect();
            luminus_checker_tokens::in_front::body(check, (result, None), |check| {
                let began = check.began();
                let function = luminus_checker_state::resolve::member(check, block, member)?;
                let mut operands = Vec::new();
                // Its binders that write a default are the callee's
                // implicit ones, found as at any call: a token by the
                // search, among the binders in scope.
                for (local, sign) in locals.into_iter().zip(&signs) {
                    if sign.asked != luminus_rules::Asked::Written {
                        continue;
                    }
                    let Value::Local(local) = local else {
                        return Err(luminus_rules::Wrong::malformed().into());
                    };
                    let part = luminus_rules::Typing::part_apart(check, |check| {
                        check.variable(Fresh::NEW, local)
                    })?;
                    operands.push((None, Operand::Walked { node, part }));
                }
                let called = call_written(check, node, function, operands)?;
                given_back(check, node, (began, called), result)
            })
        },
    );
    lambda.map(Some)
}

/// `constant e`: the checker computes `e`. Where code runs it is bound in
/// front of its statement as a constant, which the rules ask to be closed
/// and to come to a value form (`luminus_rules`, `constant.rs`); where
/// nothing runs, in what the checker computes already and at the top
/// level, it changes nothing (`language/values.md`, One modality). Before
/// a type it stands only at the head of the type of a binder (LUS2018).
pub(crate) fn computed(
    check: &mut Walking<'_>,
    node: Node,
    operand: Node,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    let began = check.began();
    let walk = |check: &mut Walking<'_>| match expected {
        Some(expected) => check_against(check, operand, expected),
        None => infer(check, operand),
    };
    let runs = crate::front::constant_in_front(check);
    let typed = if runs {
        luminus_rules::Typing::computed(check, walk)?
    } else {
        walk(check)?
    };
    if matches!(check.weak_head(typed.type_())?, Value::Sort(..)) {
        return Err(check.state.error_found_by(
            Code::MarkDoesNotFit,
            "values.md#constants-and-keys",
            at_node(node),
            Message::new(
                "`constant` before a type stands at the head of the type of a binder or of a result",
            ),
        ));
    }
    if !runs {
        check.began_unused(began)?;
        return Ok(typed);
    }
    // A part read once a later part of its statement gave its type is
    // walked in the place kept for it in front of its statement
    // (`luminus_checker_tokens`, `waiting.rs`, `place_written`), where the
    // constant is bound as anywhere else.
    match front::constant(check, node, began, typed)?.answer() {
        Some(name) => Ok(name),
        None => Err(front::no_statement_takes(
            check,
            node,
            "a `constant`",
            "values.md#constants-and-keys",
        )),
    }
}

/// Whether a number is expected, `Natural` or `Integer`. Where the type
/// expected is not known yet none is: the form's own type fits it, and
/// fixes it (`checked`). O(the head of the type).
fn number_expected(check: &mut Walking<'_>, wanted: Value) -> Stopping<bool> {
    match check.numeric(wanted).refused_as_none() {
        Ok(numeric) => Ok(matches!(
            numeric,
            Some(luminus_rules::Numeric::Natural | luminus_rules::Numeric::Integer)
        )),
        Err(Stop::Waits(_)) => Ok(false),
        Err(stop) => Err(stop),
    }
}

/// A form whose type is found, against the type expected: the two fit.
/// Apart from `check_form`, whose frame the walk nests on.
#[inline(never)]
fn check_inferred(check: &mut Walking<'_>, node: Node, expected: Expected) -> Stopping<Typed> {
    // Where some value of a type is expected, a value of the full type
    // is packed, and where a number is, a word is read: the part then
    // stands in the rule that takes it, so it is walked apart.
    let wanted = expected.type_();
    let read = match luminus_checker_tokens::pieces::fields(check, wanted)? {
        Some(_) => true,
        None => number_expected(check, wanted)?,
    };
    let typed = if read {
        let walked = luminus_rules::Typing::part_apart(check, |check| infer(check, node))?;
        if crate::some::packs(check, walked.type_(), wanted)? {
            // A value of the full type where some value of the type
            // is expected.
            return crate::some::packed(check, node, walked, expected);
        }
        match crate::operators::read_as_number(check, node, walked, expected)? {
            // An integer of a fixed type where a number is expected.
            Ok(read) => return Ok(read),
            Err(walked) => walked,
        }
    } else {
        infer(check, node)?
    };
    stand_at(check, at_node(node));
    checked(check, node, typed, expected)
}

/// A read of the cell at the address `at`, walked: `read` or `move_out`
/// by the class of what the cell holds, bound in front from `began` and
/// opened, its equation taken apart so that the value read is the
/// content.
pub(crate) fn read_at(
    check: &mut Walking<'_>,
    node: Node,
    began: luminus_rules::Began,
    at: Operand,
) -> Stopping<Typed> {
    let Operand::Walked { part, .. } = &at else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let pointer = match luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        part.type_(),
    )? {
        Some((of, Some(arguments)))
            if arguments.count() == 1
                && of.block.is_some_and(|block| {
                    luminus_checker_state::roles::plays(check, block, of.member, Role::Pointer)
                }) =>
        {
            Some(check.argument_at(arguments, 0))
        }
        _ => None,
    };
    let Some(held) = pointer else {
        return Err(check.state.error_found_by(
            Code::NoSuchField,
            "memory.md",
            at_node(node),
            Message::new(
                "`.dereference` names the cell an address points to, and this is no `Pointer`",
            ),
        ));
    };
    let free = matches!(check.class_of(held?)?, class if class.in_program == luminus_rules::Answer::Yes && class.used_once == luminus_rules::Answer::No);
    let name = if free { Role::Read } else { Role::MoveOut };
    let Some((block, member)) = check.state.role(name) else {
        return Err(luminus_checker_asking::library::missing(
            check,
            node,
            name,
            "a read of a cell",
        ));
    };
    let function = luminus_checker_state::resolve::member(check, block, member)?;
    let depth = check.state.scope().len();
    let made = luminus_checker_state::checker::unknowns(check).made();
    let read = call_written(check, node, function, vec![(Some("at"), at)])?;
    crate::places::known_read(check, node, (began, depth, made), read)
}

/// A `T` where a `Content(T)` is expected is its `.Initialized`
/// (`language/memory.md`, A cell and its content): a value of `T`, and a
/// constructor of `T`, a literal or a call whose type only that place
/// fixes, each taken at `T`. None where no `Content` is expected, where
/// the part names a constructor of `Content`, and where it is a value of
/// the `Content` expected.
fn initialized(check: &mut Walking<'_>, node: Node, expected: Expected) -> Stopping<Option<Typed>> {
    let Some((asked, Some(arguments))) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        expected.type_(),
    )?
    else {
        return Ok(None);
    };
    if arguments.count() != 1 {
        return Ok(None);
    }
    let Some((block, member)) = check.state.role(Role::Content) else {
        return Ok(None);
    };
    let is_content = |of: luminus_rules::Mentioned<'_>| {
        of.member == member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block))
    };
    if !is_content(asked) {
        return Ok(None);
    }
    let statement = check.state.statement();
    let constructor = match statement.expression(node) {
        Expression::Constructor { name } => Some(name),
        Expression::Operand { primary, .. } => match statement.expression(primary) {
            Expression::Constructor { name } => Some(name),
            Expression::Name(_)
            | Expression::Literal { .. }
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Marked { .. }
            | Expression::Operand { .. }
            | Expression::TupleType { .. }
            | Expression::Tuple { .. }
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Block { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::FunctionType { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => None,
        },
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Marked { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    };
    let takes_its_type = match constructor {
        // `.Uninitialized` and `.Initialized(v)` are of `Content`.
        Some(Some(name))
            if luminus_rules::enumerations::ContentForm::NAMES.contains(&statement.text(name)) =>
        {
            return Ok(None);
        }
        Some(_) => true,
        None => {
            matches!(
                statement.expression(node),
                Expression::Literal { kind, .. } if crate::literals::takes_the_type_expected(kind)
            ) || matches!(
                statement.expression(node),
                Expression::List { .. } | Expression::Array { .. } | Expression::Tuple { .. }
            )
        }
    };
    let initialized = luminus_rules::enumerations::ContentForm::Initialized.number();
    if takes_its_type {
        return construct_numbered(check, node, expected, initialized, move |check, asked| {
            check_against(check, node, asked)
        })
        .map(Some);
    }
    // A name and a call have a type of their own: a value of the
    // `Content` expected stands as it is. Any other form, as a `match`
    // or a block, is checked against the `Content`, and what gives its
    // value meets it there.
    if !matches!(
        statement.expression(node),
        Expression::Name(_) | Expression::Operand { .. }
    ) {
        return Ok(None);
    }
    let part = luminus_rules::Typing::part_apart(check, |check| infer(check, node))?;
    if let Some((of, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        part.type_(),
    )? && is_content(of)
    {
        return checked(check, node, part, expected).map(Some);
    }
    // A value of the full type is packed where the content is of some
    // value of it.
    construct_numbered(check, node, expected, initialized, move |check, asked| {
        if crate::some::packs(check, part.type_(), asked.type_())? {
            return crate::some::packed(check, node, part, asked);
        }
        checked(check, node, part, asked)
    })
    .map(Some)
}

/// A constructor called on its entries, against the type expected.
#[inline(never)]
fn construct_called(check: &mut Walking<'_>, node: Node, expected: Expected) -> Stopping<Typed> {
    let statement = check.state.statement();
    let Expression::Operand {
        primary,
        mut postfixes,
    } = statement.expression(node)
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Expression::Constructor { name } = statement.expression(primary) else {
        unreachable!("the guard saw a constructor");
    };
    match (
        postfixes.next().map(|node| statement.postfix(node)),
        postfixes.next(),
    ) {
        (Some(Postfix::Call(entries)), None) => {
            construct(check, node, expected, Which::Name(name), Some(entries))
        }
        // What follows reads the constructor's value, which takes its type
        // from nothing around it (`language/syntax.md`, Application,
        // Constructors).
        _ => Err(check.state.error(
            Code::ConstructorWithoutType,
            at_node(node),
            Message::new(""),
        )),
    }
}

/// Whether a function written here is a member of the block of its own:
/// it is given whole as a field of a constructor or of a tuple, in the
/// value of a definition at the top level. Building a record runs
/// nothing, so what such a function runs makes no action of the record
/// (`language/theory.md`, rule 6 of Rules): the field holds the name of
/// the member, which is an action or none by its own body.
fn lifts(check: &Walking<'_>) -> bool {
    check.state.scope().is_empty() && check.given_whole()
}

/// Writes a function as a member of the block: `walk` answers the type of
/// the function, as a term and as a value, and the function. The answer
/// is the mention of the member, which the field holds. What the walk
/// runs is a reason of that member alone. The member has its type from
/// here on, and its body when the statement stands. The walk is given
/// the body the member awaits and its signature, for the rules of its
/// function and of its type.
fn lifted<'s>(
    check: &mut Walking<'s>,
    node: Node,
    expected: Expected,
    walk: impl FnOnce(
        &mut Walking<'s>,
        AwaitedBody,
        AwaitedSignature,
    ) -> Stopping<(Typed, Value, Typed)>,
) -> Stopping<Typed> {
    let member = lifted_member(check, node, walk)?;
    let mention = check.mention(Fresh::NEW, Target::Own(member))?;
    checked(check, node, mention, expected)
}

/// The member `lifted` writes, which nothing mentions yet: a field's
/// function, or a value the block states beside its terms, as the
/// monoid of a log (`luminus_checker_asking`, `log_entries.rs`).
pub(crate) fn lifted_member<'s>(
    check: &mut Walking<'s>,
    node: Node,
    walk: impl FnOnce(
        &mut Walking<'s>,
        AwaitedBody,
        AwaitedSignature,
    ) -> Stopping<(Typed, Value, Typed)>,
) -> Stopping<Member> {
    let member = crate::definition::reserve(check, at_node(node));
    let unnamed = luminus_checker_state::checker::SelfValue(None);
    let walked = luminus_checker_state::setting::with(check, unnamed, |check| {
        luminus_rules::Typing::member_inside(check, member, walk)
    });
    let writer = &mut check.below.rules;
    match walked {
        Ok((signature, type_, function)) => {
            let defined = writer
                .declare(member, &signature)
                .map_err(luminus_rules::Refusal::from)
                .and_then(|()| writer.body_at_declared(member, function));
            let defined = match defined {
                Ok(defined) => defined,
                Err(refusal) => {
                    writer.failed(member);
                    return Err(refusal.into());
                }
            };
            check.logs.bodies.push(defined);
            crate::definition::decide_by_type(check, member, type_);
            Ok(member)
        }
        Err(stop) => {
            writer.failed(member);
            Err(stop)
        }
    }
}

/// A lambda against the type expected, a member of the block of its own
/// where it is the value of a field of the top level.
pub(crate) fn walked_lambda<'s>(
    check: &mut Walking<'s>,
    node: Node,
    parameters: Children<'s>,
    body: Node,
    expected: Expected,
) -> Stopping<Typed> {
    match lifts(check) {
        true => lifted_lambda(check, node, parameters, body, expected),
        false => lambda(check, node, (parameters, body), expected, None),
    }
}

/// A lambda as a member of the block of its own, against the type
/// expected of the field that holds it.
#[inline(never)]
fn lifted_lambda<'s>(
    check: &mut Walking<'s>,
    node: Node,
    parameters: Children<'s>,
    body: Node,
    expected: Expected,
) -> Stopping<Typed> {
    lifted(check, node, expected, |check, awaited, signature| {
        let signature = check.written_signature(expected.type_(), signature)?;
        let function = lambda(check, node, (parameters, body), expected, Some(awaited))?;
        Ok((signature, expected.type_(), function))
    })
}

/// A `function` with its binders written, as a member of the block of
/// its own, against the type expected of the field that holds it.
fn lifted_function(
    check: &mut Walking<'_>,
    node: Node,
    function_node: Node,
    kind: Option<Kind>,
    expected: Expected,
) -> Stopping<Typed> {
    lifted(check, node, expected, |check, body, signature| {
        let kind = match kind {
            None => expected_kind(check, expected)?,
            kind => kind,
        };
        let written = function(
            check,
            function_node,
            kind,
            Before::Expected(expected.type_()),
            Awaited {
                body: Some(body),
                signature: Some(signature),
            },
        )?;
        let signature = written.signature.ok_or(luminus_rules::Wrong::malformed())?;
        Ok((signature, written.type_, written.typed))
    })
}

/// The kind of the function type expected, where one is and its kind is
/// found: what a function that writes no kind takes.
fn expected_kind(check: &mut Walking<'_>, expected: Expected) -> Stopping<Option<Kind>> {
    if !matches!(check.weak_head(expected.type_())?, Value::FunctionType(_)) {
        return Ok(None);
    }
    Ok(check.telescope(expected.type_())?.kind())
}

/// A name that stands alone: a binder in scope, a name of the block in
/// work, a name of the file that an earlier statement brought, or a
/// `public` name of the prelude (`luminus_checker_state`, `resolve.rs`).
fn mention<'s>(check: &mut Walking<'s>, node: Node, name: Name) -> Stopping<Typed> {
    let written = check.state.statement().text(name);
    // A name of the expected type of a role is a role (`luminus_checker_state`, `roles.rs`).
    if check.reading_role.is_some() && check.state.find(written).is_none() {
        return crate::expected_types::mention_in_text(check, written);
    }
    if crate::loops::loop_named(check, written).is_some() {
        return Err(crate::loops::misplaced_name(check, node, &[]));
    }
    if let Some(join) = crate::labels::label_join(check, written) {
        return Ok(check.variable(Fresh::NEW, join)?);
    }
    // The label of the function of the definition in work names the
    // definition, as `self` does there, where no binder hides it.
    if let Some((label, member)) = check.statement_walk.self_label()
        && label == written
        && check.state.find(written).is_none()
    {
        crate::root_module::named_inside(check, member, at_name(name));
        if check.statement_walk.self_value_closed().is_some() {
            let (member, closed) = self_with_closed(check)?;
            let subject = check.subject();
            return crate::local::member_at(check, node, (member, &closed), None, subject);
        }
        return own(check, member);
    }
    // The label of a `type` being written names it, as `Self` does.
    if let Some(label) = crate::local::label(check, written) {
        let subject = check.subject();
        let closed = label.closed.unwrap_or_default();
        return crate::local::member_at(check, node, (label.former, &closed), None, subject);
    }
    match crate::local::find(check, written).map(|local| local.former) {
        Some(true) => {
            let subject = check.subject();
            return crate::local::called(check, node, written, None, subject);
        }
        Some(false) => return Err(crate::local::not_called(check, name)),
        None => {}
    }
    crate::root_module::mentioned(check, name);
    let run = &mut check.below.state;
    let stands = match resolve(run, written, false) {
        Resolved::Local(local) => {
            let Value::Local(local) = local else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            // A token of the scope around a lambda is read through its
            // environment (`environment.rs`).
            if let Some(typed) = crate::environment::named(check, local)? {
                return Ok(typed);
            }
            // A local with an address is read through its cell.
            if let Some(cell) = crate::cells::cell_of(check, local) {
                return crate::cells::read(check, node, local, cell);
            }
            // A record whose fields were written, used whole.
            return crate::records::used_whole(check, node, written, local);
        }
        Resolved::Own(Some(member)) => return own(check, member),
        Resolved::Own(None) => return Err(untyped(run, written, None)),
        Resolved::Stands(stands) => Some(stands),
        Resolved::Root | Resolved::Outside => bare(run, written),
    };
    match stands {
        Some(Stands::Member(block, member)) => {
            luminus_checker_state::resolve::member(check, block, *member)
        }
        Some(Stands::Failed(failure)) => Err(untyped(run, written, Some(failure))),
        Some(Stands::Module(_)) => Err(run.error(
            Code::ModuleWhereValueIsAsked,
            at_name(name),
            Message::new("a module has no type: bind it, or reach a field"),
        )),
        None if run.program().is_root(written) => Err(run.error(
            Code::ModuleWhereValueIsAsked,
            at_name(name),
            Message::new("a root is only the head of a path"),
        )),
        None => Err(unknown_name(run, name)),
    }
}

/// A name no scope binds (LUS1004), with the names in scope close to it.
pub(crate) fn unknown_name(
    run: &mut luminus_checker_state::checker::CheckerState<'_>,
    name: Name,
) -> Stop {
    let written = run.statement().text(name);
    let close = close_in_scope(run, written);
    let message = if close.is_empty() {
        Message::new("no `{name}` is in scope here")
    } else {
        Message::new("no `{name}` is in scope here; close to it: {close}").with(
            "close",
            Named::List(close.into_iter().map(Named::Text).collect()),
        )
    };
    run.error_found_by(
        Code::UnknownName,
        "syntax.md#modules-and-visibility",
        at_name(name),
        message.with("name", text(written)),
    )
}

/// A primary and what follows it: calls, and a constructor after the type
/// that gives it.
pub(crate) fn operand<'s>(
    check: &mut Walking<'s>,
    node: Node,
    primary: Node,
    postfixes: Children<'s>,
    read: crate::operators::Read,
) -> Stopping<Typed> {
    let statement = check.state.statement();
    if let Expression::Constructor { .. } = statement.expression(primary) {
        return Err(check.state.error(
            Code::ConstructorWithoutType,
            at_node(node),
            Message::new(""),
        ));
    }
    let mut postfixes: Vec<Postfix<'s>> = postfixes.map(|node| statement.postfix(node)).collect();
    // The name of a loop in work stands only as a jump, at an end of
    // the loop (`paths.rs`, `leave`).
    if let Expression::Name(head) = statement.expression(primary)
        && crate::loops::loop_named(check, statement.text(head)).is_some()
    {
        let name = statement.text(head);
        return match crate::loops::comes_back(check, node, name, &postfixes)? {
            Some(called) => Ok(called),
            None => Err(crate::loops::misplaced_name(check, node, &postfixes)),
        };
    }
    // A name that is a root or a module is the head of a path: the
    // fields after it are steps of the path, down to a member.
    let mut reached = None;
    if let Expression::Name(head) = statement.expression(primary) {
        let fields: Vec<Name> = postfixes
            .iter()
            .map_while(|postfix| match postfix {
                Postfix::Field(name) => Some(*name),
                Postfix::Call(_)
                | Postfix::Dereference
                | Postfix::Pointer
                | Postfix::Break
                | Postfix::Index(_)
                | Postfix::Constructor
                | Postfix::Error => None,
            })
            .collect();
        if let Some((stands, taken)) = luminus_checker_state::resolve::path(check, head, &fields)? {
            postfixes.drain(..taken);
            reached = Some(match stands {
                Stands::Member(block, member) => (block, *member),
                Stands::Module(_) => {
                    return Err(luminus_checker_state::resolve::no_value(check, node));
                }
                Stands::Failed(failure) => {
                    let run = &mut check.below.state;
                    let written = run.statement().text(head);
                    return Err(untyped(run, written, Some(failure)));
                }
            });
        }
    }
    // What stands before each postfix is the subject of its rule: the
    // outermost is announced first, so that each holds those inside it.
    let mut subjects: Vec<Subject> = postfixes.iter().map(|_| check.subject()).collect();
    let mut postfixes = postfixes.into_iter().peekable();
    // A call of the function of an operation on its operands alone is
    // the operation (`operators.rs`, `operation_called`).
    let callee = match (reached, statement.expression(primary)) {
        (Some(reached), _) => Some(reached),
        (None, Expression::Name(name)) => {
            let run = &mut check.below.state;
            let written = run.statement().text(name);
            luminus_checker_state::resolve::member_named(run, written)
        }
        _ => None,
    };
    // A tuple pattern names the whole of what the call gives only where
    // nothing follows it.
    let read = match subjects.len() {
        1 => read,
        _ => crate::operators::Read::Value,
    };
    // `decide(P)` where no `decide` is in scope (`decide.rs`).
    if let (None, Expression::Name(name), [Postfix::Call(entries)]) = (
        callee,
        statement.expression(primary),
        postfixes.clone().collect::<Vec<_>>().as_slice(),
    ) && statement.text(name) == "decide"
        && matches!(
            luminus_checker_state::resolve::resolve(&check.state, statement.text(name), false),
            luminus_checker_state::resolve::Resolved::Outside
        )
        && luminus_checker_state::resolve::bare(&mut check.state, statement.text(name)).is_none()
    {
        let entries: Vec<Node> = entries.collect();
        if let [entry] = entries[..]
            && statement.entry(entry).name.is_none()
        {
            return crate::decide::decided(check, node, statement.entry(entry).value);
        }
    }
    // A call of `alloca` where code runs is the cell of a local with an
    // address, with no name, bound in front of its statement: the root of
    // the path it heads (`cells.rs`, `frame_array`).
    let frame_array = match (callee, postfixes.peek()) {
        (Some((block, member)), Some(Postfix::Call(entries)))
            if crate::cells::is_frame_array(check, block, member) =>
        {
            let entries = *entries;
            postfixes.next();
            let subject = subjects.pop().expect("one subject for each postfix");
            let walk = crate::cells::frame_array_call(block, member, entries, node, Some(subject));
            Some(crate::cells::frame_array(check, node, None, walk)?)
        }
        _ => None,
    };
    let operation = match (callee, postfixes.peek()) {
        _ if frame_array.is_some() => None,
        (Some((block, member)), Some(Postfix::Call(entries))) => {
            crate::operators::operation_called(check, node, block, member, *entries, read)?
        }
        _ => None,
    };
    // A member a block bound by name stands only as a callee.
    // `Self` inside a `type` a block binds is applied to the locals it
    // closes over first.
    // So is the label of a `type` that closes over locals.
    let closed = match statement.expression(primary) {
        Expression::SelfType => check
            .statement_walk
            .self_closed()
            .cloned()
            .zip(check.state.self_type()),
        Expression::SelfValue => check
            .statement_walk
            .self_value_closed()
            .cloned()
            .zip(check.state.self_value()),
        Expression::Name(name)
            if check.statement_walk.self_value_closed().is_some()
                && check
                    .statement_walk
                    .self_label()
                    .is_some_and(|(label, _)| label == statement.text(name))
                && check.state.find(statement.text(name)).is_none() =>
        {
            Some(self_with_closed(check)?).map(|(member, closed)| (closed, member))
        }
        Expression::Name(name) => crate::local::label(check, statement.text(name))
            .and_then(|label| label.closed.zip(Some(label.former))),
        Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    };
    if let Some((closed, former)) = closed
        && let Some(Postfix::Call(entries)) = postfixes.peek()
    {
        let entries = *entries;
        postfixes.next();
        let subject = subjects.pop().expect("one subject for each postfix");
        let typed =
            crate::local::member_at(check, node, (former, &closed), Some(entries), subject)?;
        if postfixes.peek().is_none() {
            return Ok(typed);
        }
        return Err(not_built(
            check,
            node,
            "this after `Self`",
            "syntax.md#inductive-types",
        ));
    }
    let local = match statement.expression(primary) {
        Expression::Name(name) => {
            let written = statement.text(name);
            crate::local::find(check, written).map(|_| (name, written))
        }
        Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    };
    // A constant that a step or `.pointer` follows is the root of a place
    // in read-only static data (`language/values.md`, The address of a
    // constant).
    let constant = match statement.expression(primary) {
        Expression::Name(name)
            if reached.is_none()
                && frame_array.is_none()
                && operation.is_none()
                && matches!(
                    postfixes.peek(),
                    Some(
                        Postfix::Field(_)
                            | Postfix::Index(_)
                            | Postfix::Dereference
                            | Postfix::Pointer
                    )
                ) =>
        {
            let written = statement.text(name);
            match luminus_checker_asking::heads::local_of(check, written) {
                Some((Value::Local(local), _)) if check.is_constant(local) => {
                    Some(check.variable(Fresh::NEW, local)?)
                }
                Some(_) => None,
                None => {
                    match luminus_checker_state::resolve::member_named(&mut check.state, written) {
                        Some((block, member)) if local.is_none() => Some(
                            luminus_checker_state::resolve::member(check, block, member)?,
                        ),
                        _ => None,
                    }
                }
            }
        }
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    };
    // A local of the scope that a step or `.pointer` follows is the root
    // of a place (`places.rs`).
    let head = match statement.expression(primary) {
        Expression::Name(name)
            if local.is_none()
                && reached.is_none()
                && frame_array.is_none()
                && operation.is_none()
                && matches!(
                    postfixes.peek(),
                    Some(
                        Postfix::Field(_)
                            | Postfix::Index(_)
                            | Postfix::Dereference
                            | Postfix::Pointer
                    )
                ) =>
        {
            match luminus_checker_asking::heads::local_of(check, statement.text(name)) {
                Some((Value::Local(local), _)) => Some(local),
                _ => None,
            }
        }
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    };
    let root = match (head, operation, reached, local) {
        _ if let Some(at) = frame_array => Root::Local(at),
        _ if let Some(value) = constant => Root::Constant {
            value,
            name: primary,
        },
        (Some(head), _, _, _) => Root::Local(head),
        (None, Some(typed), _, _) => {
            postfixes.next();
            subjects.pop();
            Root::Value(typed)
        }
        (None, None, Some((block, member)), _) => Root::Value(
            luminus_checker_state::resolve::member(check, block, member)?,
        ),
        (None, None, None, Some((name, written))) => Root::Value(match postfixes.peek() {
            Some(Postfix::Call(entries)) => {
                let entries = *entries;
                postfixes.next();
                let subject = subjects.pop().expect("one subject for each postfix");
                crate::local::called(check, node, written, Some(entries), subject)?
            }
            // A `type` stands alone for the type at the locals it closes
            // over.
            _ if crate::local::find(check, written).is_some_and(|local| local.former) => {
                let subject = check.subject();
                crate::local::called(check, node, written, None, subject)?
            }
            _ => return Err(crate::local::not_called(check, name)),
        }),
        (None, None, None, None) => Root::Value(infer(check, primary)?),
    };
    let mut root = root;
    let mut steps = Vec::new();
    while let Some(postfix) = postfixes.next() {
        let subject = subjects.pop().expect("one subject for each postfix");
        if let Some(step) = PlaceStep::of(postfix) {
            steps.push((step, subject));
            continue;
        }
        let place = Place {
            root,
            steps: std::mem::take(&mut steps),
        };
        let typed = match postfix {
            Postfix::Pointer => {
                let read = |check: &mut Walking<'s>, place| {
                    crate::places::address_or_named(check, node, place)
                };
                before_the_postfix(check, (node, primary), place, None, read)?.0
            }
            Postfix::Call(entries) => {
                let read = |check: &mut Walking<'s>, place| {
                    crate::places::read_or_named(check, node, place)
                };
                match before_the_postfix(check, (node, primary), place, Some(entries), read)? {
                    // The call was the entries of a constructor.
                    (built, true) => built,
                    (typed, false) => {
                        let typed = named(check, node, subject.began(), typed)?;
                        call(check, node, typed, subject, entries)?
                    }
                }
            }
            // `.(` after an operand names the constructor with no name of
            // the type on its left, whatever stands there: a step with no
            // name is no field (`language/syntax.md`, Grammar, `.`). Its
            // entries are the call after it.
            Postfix::Constructor => {
                let read = |check: &mut Walking<'s>, place| {
                    crate::places::read_or_named(check, node, place)
                };
                let (typed, _) = before_the_postfix(check, (node, primary), place, None, read)?;
                let typed = named(check, node, subject.began(), typed)?;
                let entries = match postfixes.next_if(|next| matches!(next, Postfix::Call(_))) {
                    Some(Postfix::Call(entries)) => {
                        subjects.pop();
                        Some(entries)
                    }
                    _ => None,
                };
                let type_ = former_applied(check, primary, typed)?;
                construct(check, node, type_, Which::Name(None), entries)?
            }
            // `break` is the one field of the name of a loop, which a
            // jump reads (`loops.rs`, `jump`); no other value has it.
            Postfix::Break => {
                return Err(check.state.error_found_by(
                    Code::NoSuchField,
                    "syntax.md#grammar",
                    at_node(node),
                    Message::new(
                        "only the name of a loop has the field `break`, called: `name.break(value)`",
                    ),
                ));
            }
            Postfix::Field(_) | Postfix::Dereference | Postfix::Index(_) | Postfix::Error => {
                return Err(not_built(
                    check,
                    node,
                    "this after an operand",
                    "syntax.md#grammar",
                ));
            }
        };
        root = Root::Value(typed);
    }
    let read = |check: &mut Walking<'s>, place| crate::places::read_or_named(check, node, place);
    Ok(before_the_postfix(check, (node, primary), Place { root, steps }, None, read)?.0)
}

/// What stands before a postfix of an operand, as `read` reaches its
/// place, and whether the call given was taken. A field step after what
/// stands for a type names a constructor of it, as `.(` does on the one
/// path of a constructor with its type (`language/syntax.md`, Application,
/// A constructor with its type): its entries are the call after it where
/// the step is the last before the call, and the steps after it are of
/// the value built. A loop over the constructors named along the place.
fn before_the_postfix<'s>(
    check: &mut Walking<'s>,
    (node, primary): (Node, Node),
    mut place: Place,
    mut call: Option<Children<'s>>,
    read: impl Fn(&mut Walking<'s>, Place) -> Stopping<crate::places::Read>,
) -> Stopping<(Typed, bool)> {
    loop {
        let named = match read(check, place)? {
            crate::places::Read::Typed(typed) => return Ok((typed, false)),
            crate::places::Read::Named(named) => named,
        };
        let entries = match named.rest.is_empty() {
            true => call.take(),
            false => None,
        };
        let taken = entries.is_some();
        let type_ = former_applied(check, primary, named.type_)?;
        let built = construct(check, node, type_, Which::Name(Some(named.name)), entries)?;
        if taken {
            return Ok((built, true));
        }
        place = Place {
            root: Root::Value(built),
            steps: named.rest,
        };
    }
}

/// Whether what stands before a dot is a type, so that the dot names a
/// constructor of it: its type is a sort, or it is the former of a `type`.
/// Anything else is a value, and the dot reads a field of it.
pub(crate) fn stands_for_a_type(check: &mut Walking<'_>, typed: &Typed) -> Stopping<bool> {
    if luminus_checker_asking::shapes::kind(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        typed.type_(),
    )? == luminus_checker_asking::shapes::Kind::Sort
    {
        return Ok(true);
    }
    let value = check.value(typed)?;
    Ok(
        match luminus_checker_asking::shapes::called(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            value,
        )? {
            Some((mentioned, _)) => matches!(
                match mentioned.block {
                    Some(block) => block.declaration(mentioned.member),
                    None => check.writer().declaration(mentioned.member),
                },
                Some(luminus_rules::terms::Declaration::Former { .. })
            ),
            _ => false,
        },
    )
}

/// What a constructor or a tuple of a type is, for the reading of its
/// entries: erased where the type is of class `ghost` at its declaration.
pub(crate) fn builds(check: &mut Walking<'_>, type_: Value) -> Stopping<Callee> {
    Ok(match check.declared_erased(type_).decided() {
        Ok(Ok(true)) => Callee::Erased,
        // A class that waits on an unknown counts as one used once: its
        // entries are counted, which an erased one is too, and the rules
        // judge the class once it is known.
        Ok(Ok(false)) | Err(Stop::Waits(_)) => Callee::Counted,
        Ok(Err(refused)) => return Err(refused.wrong().into()),
        Err(stop) => return Err(stop),
    })
}

/// The rule of a projection, for the field of a name. Where the type of
/// the value waits on an unknown, so does the reading. A path goes
/// through each some-type to its value, in a loop: O(the some-types).
pub(crate) fn project<'s>(
    check: &mut Walking<'s>,
    mut value: Typed,
    mut subject: Subject,
    name: Name,
) -> Stopping<Typed> {
    let written = check.state.statement().text(name);
    loop {
        if let Some(on) = check.waits_on(value.type_())? {
            let type_ = None;
            let step = Step::Project {
                value,
                subject,
                name,
            };
            return postpone(check, step, type_, on, at_name(name));
        }
        let whole_value = check.value(&value)?;
        let position = constructor_field_signs(check, value.type_(), Some(whole_value))?.and_then(
            |(_, signs)| {
                signs
                    .iter()
                    .position(|field| field.name.as_deref() == Some(written))
            },
        );
        let Some(position) = position else {
            // A path goes through some value of a type to the value.
            if let Some(count) = luminus_checker_tokens::pieces::fields(check, value.type_())? {
                let whole = with_its_type(check, value, subject.began())?;
                value = check.projection(Fresh::NEW, whole, &subject, count as u32 - 1)?;
                subject = check.subject();
                continue;
            }
            return Err(check.state.error_found_by(
                Code::NoSuchField,
                "memory.md",
                at_name(name),
                Message::new("this value has no field `{name}`").with("name", text(written)),
            ));
        };
        let whole = with_its_type(check, value, subject.began())?;
        let whole_type = whole.type_();
        let projected = check.projection(Fresh::NEW, whole, &subject, position as u32)?;
        taken_out(check, whole_type, projected.type_(), name)?;
        return Ok(projected);
    }
}

/// Refuses a field path that takes a value used once out of a value
/// whose constructor its module does not export (LUS4022): the module
/// alone opens its resources. A field that is copied is read through
/// any constructor. A field whose class is not known, as one of a type
/// parameter, is refused with those used once: the same program is
/// written with the parameter `free Type`, which the error says.
fn taken_out(check: &mut Walking<'_>, type_: Value, field_type: Value, name: Name) -> Stopping<()> {
    let Some((mentioned, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(());
    };
    let run = &check.below.state;
    let hidden = run
        .constructors(mentioned.block, mentioned.member)
        .is_some_and(|constructors| constructors.iter().any(|constructor| !constructor.public));
    let Some(module) = run.home(mentioned.block).filter(|_| hidden) else {
        return Ok(());
    };
    match check.class_of(field_type).refused_as_none()? {
        Some(class) if class.used_once != luminus_rules::Answer::No => {}
        _ => return Ok(()),
    }
    // A field whose type is a type parameter is copied where the
    // parameter is declared so.
    let message = match check.weak_head(field_type)? {
        Value::Local(_) => Message::new(
            "this field may be used once, as its type is a type parameter, and `{module}` \
             does not export the constructor that holds it: declare the parameter `free \
             Type`, or call a function of the module",
        ),
        Value::Sort(..)
        | Value::FunctionType(_)
        | Value::Function(_)
        | Value::Rigid(_)
        | Value::TupleType(_)
        | Value::Tuple(_)
        | Value::Constructed(_)
        | Value::Unknown(_)
        | Value::Neutral(_)
        | Value::Suspended(_)
        | Value::Over(_)
        | Value::Literal(_) => Message::new(
            "this field is used once, and `{module}` does not export the constructor that \
             holds it: call a function of the module",
        ),
    };
    Err(check.state.error_found_by(
        Code::TokensOpenedOutsideModule,
        "syntax.md#modules-and-visibility",
        at_name(name),
        message.with("module", text(module.name())),
    ))
}

/// The rule of a call, over the entries of the source. Where the type of
/// the function waits on an unknown, so does the call.
pub(crate) fn call<'s>(
    check: &mut Walking<'s>,
    node: Node,
    function: Typed,
    subject: Subject,
    entries: Children<'s>,
) -> Stopping<Typed> {
    let function_type = function.type_();
    // Whether the arguments are counted is the kind of the callee: a
    // call through a function type whose kind is not found yet waits
    // for it.
    let waits = match check.waits_on(function_type)? {
        Some(on) => Some(on),
        None => check.kind_waits(function_type)?,
    };
    if let Some(on) = waits {
        let step = Step::Call {
            node,
            function,
            subject,
            entries,
        };
        return postpone(check, step, None, on, at_node(node));
    }
    let telescope = check.telescope(function_type)?;
    // A proof whose type is a row over the fields of a constructor has
    // the parameters of the type given already.
    let mut signs = check.signature(&telescope)?;
    signs.drain(..telescope.given() as usize);
    let callee = kind_of_callee(check, &telescope)?;
    let filled = read_entries(
        check,
        node,
        entries,
        &signs,
        callee,
        Entries::Values,
        One::ByPlace,
    )?;
    stand_at(check, at_node(node));
    let count = signs.len();
    let called = check.value(&function)?;
    let left_out = entries_left_out(check, &filled);
    let mut met = met_in_one_binder(check, node, function_type, &filled, &left_out)?;
    let last = luminus_checker_tokens::given_last(check, &telescope, &left_out)?;
    let function = luminus_checker_tokens::checked::inferred_here(check, function)?;
    let step = check.call(Fresh::NEW, function, &subject, count)?;
    luminus_checker_tokens::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        match met.remove(&position) {
            Some(Met::Binder(type_)) => {
                let type_ =
                    luminus_checker_asking::unify::written_back(check, type_, parameter.expected)?;
                return Ok(Answer::Given(type_));
            }
            Some(Met::Entry(entry, part)) => {
                let part = checked(check, entry, part, parameter.expected)?;
                return Ok(Answer::Given(part));
            }
            None => {}
        }
        // The fuel of a loop that reads a binder given last is given last
        // too.
        if filled[position].is_none()
            && (parameter.last || !luminus_checker_tokens::goes_last(check, position))
            && let Some(fuel) =
                luminus_checker_tokens::fuel::at_call(check, called, &parameter, at_node(node))
        {
            return fuel.map(Answer::from);
        }
        argument(check, node, filled[position], parameter, &signs[position])
    })
}

/// What a call gives where its entries meet in one binder.
enum Met {
    /// The binder the call leaves out, given the type they meet in.
    Binder(Value),
    /// An entry walked apart, checked at the type of its binder: read in
    /// the system met, or as it was walked.
    Entry(Node, Typed),
}

/// Where nothing runs, the entries of the binders whose type is one
/// binder the call leaves out meet by the rule of numbers, whichever comes
/// first (`language/values.md`, Propositions over numbers): the binder is
/// the system they meet in, where they are numbers that are no one type,
/// and each entry is read there, a word by its view. An entry with no
/// type of its own takes the type met; one whose type waits leaves the
/// binder to unification. Each entry walked to find its type is given to
/// the call as walked, so no entry is walked twice. O(the binders and the
/// entries).
fn met_in_one_binder(
    check: &mut Walking<'_>,
    call: Node,
    function_type: Value,
    filled: &[Option<Node>],
    left_out: &[bool],
) -> Stopping<luminus_structures::Map<usize, Met>> {
    let mut met = luminus_structures::Map::default();
    if !check.position_here().erased() {
        return Ok(met);
    }
    let mut telescope = check.telescope(function_type)?;
    if telescope.given() != 0 {
        return Ok(met);
    }
    // Each binder left out, with the entries whose type is it.
    let mut binders: Vec<(usize, Value, Vec<usize>)> = Vec::new();
    for position in 0..telescope.count() as usize {
        let type_ = check.parameter(&telescope)?;
        let weak = check.weak_head(type_)?;
        if let Some(binder) = binders.iter_mut().find(|binder| binder.1 == weak)
            && filled.get(position).copied().flatten().is_some()
            && !left_out[position]
        {
            binder.2.push(position);
        }
        let variable = check.bind(&mut telescope)?;
        if left_out.get(position) == Some(&true) {
            binders.push((position, variable, Vec::new()));
        }
    }
    for (binder, _, entries) in binders {
        if entries.len() < 2 {
            continue;
        }
        let mut kinds = Vec::new();
        let mut below_zero = false;
        let mut walked = Vec::new();
        let mut numbers = true;
        for &position in &entries {
            let Some(entry) = filled[position] else {
                continue;
            };
            if crate::operators::takes_its_type(check, entry) {
                below_zero |= crate::operators::below_zero(check, entry);
                continue;
            }
            let part = luminus_rules::Typing::part_apart(check, |check| infer(check, entry))?;
            let type_ = part.type_();
            walked.push((position, entry, part));
            if check.waits_on(type_)?.is_some() {
                numbers = false;
                break;
            }
            match check.numeric(type_)? {
                kind @ (luminus_rules::Numeric::Natural
                | luminus_rules::Numeric::Integer
                | luminus_rules::Numeric::Fixed { .. }) => {
                    kinds.push(kind);
                }
                luminus_rules::Numeric::Part
                | luminus_rules::Numeric::Rational
                | luminus_rules::Numeric::Float { .. }
                | luminus_rules::Numeric::Other => {
                    numbers = false;
                    break;
                }
            }
        }
        // Words of one sign and width meet in their type, as unification
        // has it; a `Natural`, an `Integer` or two types meet by the rule.
        let of_one_type = kinds.windows(2).all(|pair| pair[0] == pair[1])
            && !kinds.iter().any(|kind| {
                matches!(
                    kind,
                    luminus_rules::Numeric::Natural | luminus_rules::Numeric::Integer
                )
            });
        // An entry walked is the call's, at the type of its binder, where
        // the entries do not meet by the rule: walked again, what its walk
        // left waiting would be taken up twice.
        if !numbers || walked.is_empty() || of_one_type {
            for (position, entry, part) in walked {
                met.insert(position, Met::Entry(entry, part));
            }
            continue;
        }
        let form = "arguments that meet in one binder";
        let meet = crate::operators::number_meet(kinds, below_zero);
        let system = match meet {
            luminus_checker_state::operations::Domain::Integer => Role::Integer,
            luminus_checker_state::operations::Domain::Natural
            | luminus_checker_state::operations::Domain::Machine
            | luminus_checker_state::operations::Domain::Part
            | luminus_checker_state::operations::Domain::Rational
            | luminus_checker_state::operations::Domain::Float => Role::Natural,
        };
        let system = luminus_checker_asking::library::library(check, call, system, form)?;
        let of = check.as_expected(&system)?;
        let system = check.value(&system)?;
        met.insert(binder, Met::Binder(system));
        // Each entry read in the system they meet in, a word by its view.
        for (position, entry, part) in walked {
            let operand = Operand::Walked { node: entry, part };
            let Operand::Walked { part, .. } =
                crate::operators::met(check, entry, form, operand, meet, of)?
            else {
                return Err(Stop::from(luminus_rules::Wrong::malformed()));
            };
            met.insert(position, Met::Entry(entry, part));
        }
    }
    Ok(met)
}

/// The rule of a call over operands the checker gives, each filling the
/// binder of its name or the next written one (`luminus_checker_tokens`, `called.rs`,
/// `call_written`): an operand that is a part of the source is walked
/// against its binder (`entry`).
pub(crate) fn call_written(
    check: &mut Walking<'_>,
    node: Node,
    function: Typed,
    operands: Vec<(Option<&str>, Operand)>,
) -> Stopping<Typed> {
    luminus_checker_tokens::called::call_written(check, node, function, operands, &mut entry)
}

/// An entry of the source given to a binder of a call the checker
/// writes, walked as an entry of a call of the source is
/// (`call.rs`, `argument`).
pub(crate) fn entry(
    check: &mut Walking<'_>,
    call: Node,
    entry: Node,
    parameter: luminus_rules::Parameter,
    sign: &luminus_rules::Sign,
) -> Stopping<luminus_checker_tokens::checked::Answer> {
    argument(check, call, Some(entry), parameter, sign)
}

/// Walks a part apart, to find its type before the call it is an
/// operand of is known.
pub(crate) fn walked(check: &mut Walking<'_>, node: Node) -> Stopping<Operand> {
    let part = luminus_rules::Typing::part_apart(check, |check| infer(check, node))?;
    Ok(Operand::Walked { node, part })
}

/// Whether a type is a sort, or may become one: one that waits on an
/// unknown or on a variable.
fn may_be_sort(check: &mut Walking<'_>, type_: Value) -> Stopping<bool> {
    let weak = check.weak_head(type_)?;
    Ok(matches!(
        check.shape(weak)?.0,
        Shape::Sort(..) | Shape::Unknown { .. } | Shape::Neutral(_)
    ))
}

/// What a function is as a callee, by the kind of its type: erased, or
/// counted where it runs, is tracked or is run by the checker.
fn kind_of_callee(
    check: &mut Walking<'_>,
    telescope: &luminus_rules::Telescope,
) -> Stopping<Callee> {
    Ok(match check.telescope_kind(telescope)? {
        Kind::Erased => Callee::Erased,
        Kind::Runs | Kind::Tracked | Kind::Checked => Callee::Counted,
    })
}

/// What a function of a type is as a callee.
pub(crate) fn callee_of(check: &mut Walking<'_>, type_: Value) -> Stopping<Callee> {
    let telescope = check.telescope(type_)?;
    kind_of_callee(check, &telescope)
}

/// The rule of a call over operands the checker gives, of a function
/// walked since `subject` was asked: they fill its first binders, in
/// order, and the entries the source writes after them, where there are,
/// are read against the binders left as any list is (`call.rs`).
pub(crate) fn call_with<'s>(
    check: &mut Walking<'s>,
    node: Node,
    function: Typed,
    subject: Subject,
    given: Vec<Operand>,
    written: Option<(Children<'s>, Callee)>,
) -> Stopping<Typed> {
    let telescope = check.telescope(function.type_())?;
    let signs = check.signature(&telescope)?;
    let count = given.len();
    if count > signs.len() {
        return Err(Stop::from(luminus_rules::Wrong::ArgumentCount));
    }
    let mut filled: Vec<Option<Operand>> = given.into_iter().map(Some).collect();
    filled.resize_with(signs.len(), || None);
    if let Some((entries, callee)) = written {
        let read = read_entries(
            check,
            node,
            entries.into_iter(),
            &signs[count..],
            callee,
            Entries::Values,
            One::ByPlace,
        )?;
        for (slot, entry) in filled[count..].iter_mut().zip(read) {
            *slot = entry.map(Operand::Node);
        }
    }
    stand_at(check, at_node(node));
    fill_and_call(check, node, function, subject, signs, filled, &mut entry)
}

/// The rule of a tuple at the tuple type expected over operands the
/// checker gives, each filling the field of its name: a field none fills
/// is left out, and found as a tuple of the source that leaves it out
/// finds it, a token by the search. O(the fields).
pub(crate) fn tuple_written(
    check: &mut Walking<'_>,
    node: Node,
    operands: Vec<(&str, Operand)>,
    expected: Expected,
) -> Stopping<Typed> {
    let weak = check.weak_head(expected.type_())?;
    let telescope = check.open(weak)?;
    let signs = check.signature(&telescope)?;
    let mut filled: Vec<Option<Operand>> = (0..signs.len()).map(|_| None).collect();
    for (name, operand) in operands {
        let position = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(name))
            .ok_or(luminus_rules::Wrong::ArgumentCount)?;
        filled[position] = Some(operand);
    }
    let left_out: Vec<bool> = filled.iter().map(Option::is_none).collect();
    let last = luminus_checker_tokens::given_last(check, &telescope, &left_out)?;
    stand_at(check, at_node(node));
    let step = check.tuple(Fresh::NEW, expected, signs.len())?;
    luminus_checker_tokens::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        let operand = filled[position].take();
        operand_answer(
            check,
            node,
            operand,
            parameter,
            &signs[position],
            &mut entry,
        )
    })
}

/// What a function a lambda the checker writes calls gives back, at the
/// result the lambda is asked: the call as it is, but where the result
/// asked is a tuple that asks every field the call's names and more, as
/// where a log's entries are asked to be found (`language/syntax.md`, A written log
/// where one is found), the call is bound in front, opened into its
/// fields, and the result asked is the tuple of the fields of that name
/// that are no token, the rest found there, a token by the search, which
/// takes the entries of a log off its index (`luminus_checker_asking`, `log_entries.rs`).
fn given_back(
    check: &mut Walking<'_>,
    node: Node,
    (began, called): (luminus_rules::Began, Typed),
    result: Expected,
) -> Stopping<Typed> {
    let asked = check.weak_head(result.type_())?;
    let has = check.weak_head(called.type_())?;
    if luminus_checker_asking::shapes::kind(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        asked,
    )? != luminus_checker_asking::shapes::Kind::TupleType
        || luminus_checker_asking::shapes::kind(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            has,
        )? != luminus_checker_asking::shapes::Kind::TupleType
    {
        check.began_unused(began)?;
        return checked(check, node, called, result);
    }
    let asked_names: Vec<Option<String>> = {
        let telescope = check.open(asked)?;
        check
            .signature(&telescope)?
            .into_iter()
            .map(|sign| sign.name)
            .collect()
    };
    let has_names: Vec<Option<String>> = {
        let telescope = check.open(has)?;
        check
            .signature(&telescope)?
            .into_iter()
            .map(|sign| sign.name)
            .collect()
    };
    // Only where the result asked has fields more than the call gives, as
    // the entries of a log asked to be found, and asks every field it
    // gives: anything else is compared as it is.
    let asks_every_given = has_names.iter().all(|name| {
        name.as_deref().is_some_and(|name| {
            asked_names
                .iter()
                .any(|asked| asked.as_deref() == Some(name))
        })
    });
    if asked_names == has_names || !asks_every_given {
        return checked(check, node, called, result);
    }
    let Some(locals) =
        luminus_checker_tokens::in_front::opened(check, node, began, called, has_names.len())?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let mut operands = Vec::new();
    for (local, name) in locals.into_iter().zip(&has_names) {
        let Some(name) = name.as_deref() else {
            continue;
        };
        if !asked_names
            .iter()
            .any(|asked| asked.as_deref() == Some(name))
        {
            continue;
        }
        let Some(type_) = check.type_of_value(Value::Local(local))? else {
            continue;
        };
        if matches!(
            check
                .held(None, type_, luminus_rules::Held::Linear)
                .refused_as_none()?,
            Some(luminus_rules::Held::Tracked)
        ) {
            continue;
        }
        let part =
            luminus_rules::Typing::part_apart(check, |check| check.variable(Fresh::NEW, local))?;
        operands.push((name, Operand::Walked { node, part }));
    }
    tuple_written(check, node, operands, result)
}

/// The rule of a `match` over the branches of the source. The motive is
/// the type expected, whatever the scrutinee.
fn match_<'s>(
    check: &mut Walking<'s>,
    node: Node,
    scrutinee: Node,
    branches: Children<'s>,
    expected: Expected,
) -> Stopping<Typed> {
    let first = branches
        .clone()
        .find_map(|branch| check.state.statement().branch(branch))
        .map(|branch| branch.pattern);
    let walked = scrutinee_walked(check, scrutinee, first)?;
    match_on(check, node, scrutinee, branches, walked, expected)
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
    let path = refined_path(check, scrutinee)?;
    let began = check.began();
    let walked = crate::ends::settled(check, |check| {
        luminus_rules::Typing::part_apart(check, |check| match (path, first) {
            (Some(field), _) => Ok::<_, Stop>(check.variable(Fresh::NEW, field)?),
            (None, Some(pattern)) => crate::statements::taken_apart(check, scrutinee, pattern),
            (None, None) => infer(check, scrutinee),
        })
    })?;
    walked.and_then(|walked| {
        let named = front::named_with_its_type(check, scrutinee, began, walked)?;
        let value = check.value(&named)?;
        Ok((named, value))
    })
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
    check: &mut Walking<'s>,
    scrutinee: Node,
) -> Stopping<Option<luminus_rules::Local>> {
    let statement = check.state.statement();
    let Expression::Operand { primary, postfixes } = statement.expression(scrutinee) else {
        return Ok(None);
    };
    let Expression::Name(head) = statement.expression(primary) else {
        return Ok(None);
    };
    let mut steps = Vec::new();
    for postfix in postfixes.map(|postfix| statement.postfix(postfix)) {
        match postfix {
            Postfix::Field(name) => steps.push(statement.text(name)),
            Postfix::Call(_)
            | Postfix::Dereference
            | Postfix::Pointer
            | Postfix::Break
            | Postfix::Index(_)
            | Postfix::Constructor
            | Postfix::Error => return Ok(None),
        }
    }
    if steps.is_empty()
        || !check
            .token_frames()
            .any::<luminus_checker_tokens::in_front::Front>()
    {
        return Ok(None);
    }
    let Some((Value::Local(mut at), _)) =
        luminus_checker_asking::heads::local_of(check, statement.text(head))
    else {
        return Ok(None);
    };
    if check.local_value(at).is_some() || crate::cells::cell_of(check, at).is_some() {
        return Ok(None);
    }
    for step in steps {
        let type_ = check.local_type(at);
        let Some((fields, signs)) = field_signs(check, type_).refused_as_none()?.flatten() else {
            return Ok(None);
        };
        let Some(index) = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(step))
        else {
            return Ok(None);
        };
        let Some(bindings) =
            luminus_checker_tokens::in_front::opened_local(check, at, fields.count)?
        else {
            return Ok(None);
        };
        let Some(Value::Local(field)) = bindings.get(index).copied() else {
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
    let rows = crate::rows::branches(check.state.statement(), branches);
    // A split reads the type of the scrutinee, and one that takes it
    // apart by its constructors asks each whether it fits the value
    // (`Check::probe`), which reads its head. Rows that split nothing
    // read neither, and wait on nothing.
    let splits = crate::rows::splits(check.state.statement(), &rows, None);
    let waits = match splits {
        false => None,
        true => match check.waits_on(scrutinee_type)? {
            Some(on) => Some(on),
            None if crate::rows::opened_by_fields(check, scrutinee_type)? => None,
            None => check.waits_on(scrutinee_value)?,
        },
    };
    if let Some(on) = waits {
        // Its ends are walked when the walk is taken up, after its
        // statement may have gone on.
        let ends = crate::writes::ends_at(check, node);
        crate::meetings::decided_before(check, node, ends)?;
        let step = Step::Match {
            node,
            scrutinee,
            branches,
            value: walked,
            expected,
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
    rows: &[luminus_reduced::Branch],
    rest: Option<Node>,
    walked: Settled<Scrutinee>,
    expected: Option<Expected>,
) -> Stopping<Option<Typed>> {
    let statement = check.state.statement();
    if !crate::rows::splits(statement, rows, rest) {
        // Rows that only name the scrutinee read nothing of it.
        let section = match rest {
            Some(_) => "syntax.md#blocks",
            None => "syntax.md#match",
        };
        let at = (node, scrutinee, section);
        return crate::rows::written(check, at, rows, rest, walked, None, expected);
    }
    // The rows read the type of the scrutinee here, where its statement
    // ended, whose head waits no longer (`luminus_checker_tokens`,
    // `stages.rs`, `pattern_asks`).
    let at = walked.boundary();
    luminus_checker_tokens::stages::pattern_asks(check, at, walked.get().0.type_())?;
    // A `match` on an address takes apart the value in the cell, read for
    // its tag (`tags.rs`).
    let mut address = None;
    let walked = match crate::tags::in_cell(check, scrutinee, &walked.get().0)? {
        Some((tag, value)) => walked.and_then(|(typed, _)| {
            address = Some((check.value(&typed)?, typed.type_()));
            check.given_up(typed);
            let tag = luminus_checker_tokens::checked::inferred_here(check, tag)?;
            Ok((tag, value))
        })?,
        None => walked,
    };
    let (scrutinee_type, scrutinee_value) = (walked.get().0.type_(), walked.get().1);
    // The ends of a binding are those of its block, whose value a branch
    // after `else` gives.
    let ends = match rest {
        Some(_) => crate::rows::in_block(check, |_, writing| Ok(writing.ends))?,
        None => crate::writes::ends_at(check, node),
    };
    // A rule that reads the motive before its branches reads it decided.
    if check.reads_motive(scrutinee_type)? {
        crate::meetings::decided_before(check, node, ends)?;
    }
    let sides = (scrutinee_type, scrutinee_value);
    if rest.is_none()
        && let Some(expected) = expected
        && let Some(cast) = transport(check, node, rows, sides, expected)?
    {
        // The cast holds the proof as its value written back, where
        // nothing is counted: the walk of the scrutinee stands nowhere.
        check.given_up(walked.walked().0);
        return Ok(Some(cast));
    }
    // The branches after `else` give the value of the block, and a proof
    // is taken apart for what the block gives: the block has a type.
    let section = match rest {
        Some(_) => {
            let of_proof = check.is_proposition(scrutinee_type).refused_as_none()? == Some(true);
            if !rows.is_empty() || of_proof {
                crate::rows::in_block(check, |check, writing| {
                    Ok(check.sequence_type(&mut writing.sequence).map(|_| ())?)
                })?;
            }
            "syntax.md#blocks"
        }
        None => "syntax.md#match",
    };
    crate::rows::written(
        check,
        (node, scrutinee, section),
        rows,
        rest,
        walked,
        address,
        expected,
    )
}
