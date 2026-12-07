//! The dispatch on the form of an expression: `infer_form` and
//! `check_form` match on the form and call its rule, and a form whose
//! type is found is fitted to the type expected (`check_inferred`).
//!
//! The forms with a module of their own: a block and its statements
//! (`blocks/`), a function and a lambda (`functions/`), the binders of a
//! signature (`signatures.rs`), a tuple (`tuples.rs`), a constructor
//! (`constructors.rs`), casts and equal types (`casts.rs`), a name
//! (`names.rs`), a call (`calls/`), a `match` (`patterns/`) and a path
//! (`places/`).
//!
//! **Not built yet.** The forms LUS9004 is raised for here are `constant`
//! in a part whose type was found late, and the forms that no rule takes.
//! A part whose walk waited on an unknown and then gives a new value has
//! no statement to be bound in front of (LUS2002).
//!
//! Time: O(1) for each node beside the rule of its form.

use crate::blocks::block::block;
use crate::calls::entries::hole;
use crate::construction::constructors::{construct, construct_called};
use crate::construction::tuples::{tuple, tuple_of_its_fields, tuple_type};
use crate::definitions::lifted::{lifted_function, lifts, walked_lambda};
use crate::front::bound_in_front;
use crate::functions::function::{Awaited, Before, expected_kind, function, kind_asked};
use crate::meetings::meeting::Begins;
use crate::names::{mention, named_member, self_with_closed, unapplied};
use crate::patterns::matches::{match_, match_on, scrutinee_of_match};
use crate::places::cells::initialized;
use crate::places::operand::operand;
use crate::walk::entries::{
    check_against, infer, infer_meeting, not_built, unknown_expected, written_type,
};
use crate::walk::root::Walking;
use crate::walk::root::lend;
use crate::walk::steps::{Step, postpone};
use luminus_abstract_syntax::{Expression, FunctionWritten, Node, Statement, TypeSource};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Answered as _, Reading as _, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::roles::own;
use luminus_checker_state::waited::Waited;
use luminus_checker_tokens::call::called::Which;
use luminus_checker_tokens::call::checked::{checked, sort, stand_at};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_names::marks::{Marking, marking};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::{Expected, Fresh, Shape, Typed, Value};

// tidy(decides expression_hole): a match that names every form: a `_` goes to `infer_other`, which
// walks it
// tidy(decides expression_marked): sends a marked node to `marking`
pub(crate) fn infer_form<'s>(
    check: &mut Walking<'s>,
    node: Node,
    result: Option<Expected>,
) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    match statement.expression(node) {
        Expression::Operand { primary, postfixes } => operand(
            check,
            node,
            primary,
            postfixes,
            (crate::operators::operation::Read::Value, result),
        ),
        Expression::Name(name) => mention(check, node, name),
        Expression::Sort => sort(&mut check.asking(), None, false),
        Expression::Marked { .. } if matches!(marking(statement, node), Marking::Sort(..)) => {
            let Marking::Sort(class, lowest, _) = marking(statement, node) else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            sort(&mut check.asking(), class, lowest)
        }
        Expression::TupleType { binders } => {
            let binders: Vec<Node> = binders.collect();
            tuple_type(check, &binders)
        }
        Expression::SelfType if check.statement_walk.self_closed().is_some() => {
            let subject = check.checker.rules.counting().subject();
            crate::definitions::local::self_called(check, node, None, subject)
        }
        Expression::SelfType if check.checker.scope.self_type().is_some() => {
            let former = check
                .checker
                .scope
                .self_type()
                .ok_or(luminus_rules::Wrong::malformed())?;
            own(&mut check.checker, former)
        }
        Expression::SelfValue if crate::loops::local_recursion::self_join(check).is_some() => {
            let join = crate::loops::local_recursion::self_join(check)
                .ok_or(luminus_rules::Wrong::malformed())?;
            Ok(check.typing().variable(Fresh::NEW, join)?)
        }
        Expression::SelfValue if check.statement_walk.self_value_closed().is_some() => {
            let (member, closed) = self_with_closed(check)?;
            let subject = check.checker.rules.counting().subject();
            crate::definitions::local::member_at(check, node, (member, &closed), None, subject)
        }
        Expression::SelfValue if check.checker.scope.self_value().is_some() => {
            let member = check
                .checker
                .scope
                .self_value()
                .ok_or(luminus_rules::Wrong::malformed())?;
            crate::definitions::root_module::named_inside(
                &mut check.checker,
                &mut check.statement_walk,
                member,
                at_node(node),
            );
            own(&mut check.checker, member)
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

/// A mark that changes a class, out of the head of the type of a binder
/// or of a field of a result tuple (LUS2018).
fn holding_out_of_place(
    check: &mut Checker<'_>,
    node: Node,
) -> luminus_checker_state::checker::Stop {
    check.error_found_by(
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
// tidy(decides expression_marked): sends a marked node to `marking`
// tidy(decides expression_hole): a `_` walked where no type is asked
fn infer_other<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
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
                crate::definitions::local::unbound_type(check, Some(class), operand)
            }
            // A mark that changes nothing is the type it stands on, read
            // as any type written.
            Marking::Holding {
                class,
                constant: false,
                operand,
            } => {
                let typed = written_type(check, operand)?;
                if check
                    .checker
                    .rules
                    .converting()
                    .settled_head(typed.type_())?
                    .sort_parts()
                    .is_none()
                {
                    return Err(holding_out_of_place(&mut check.checker, node));
                }
                let type_ = check.typing().value(&typed)?;
                stand_at(check.tokens().checker, at_node(node));
                check.checker.rules.counting().mark_inside(class, type_)?;
                Ok(typed)
            }
            Marking::Holding { .. } => Err(holding_out_of_place(&mut check.checker, node)),
            Marking::Plain | Marking::Sort(..) => Err(luminus_rules::Wrong::malformed().into()),
        },
        Expression::Hole => {
            match hole(
                &mut lend!(check, Tokens),
                &mut check.statement_walk,
                node,
                None,
            )? {
                Ok(typed) => Ok(typed),
                Err((on, expected)) => {
                    let step = Step::Check { node, expected };
                    postpone(check, step, Some(expected), on, at_node(node))
                }
            }
        }
        Expression::Type { .. } => crate::definitions::local::unbound_type(check, None, node),
        // `Self` names a `type` and `self` a function only in its body.
        Expression::SelfType => Err(check.checker.error_found_by(
            Code::UnknownName,
            "syntax.md#modules-and-visibility",
            at_node(node),
            Message::new("no `Self` is in scope here: it names a `type` in its body"),
        )),
        Expression::SelfValue => Err(check.checker.error_found_by(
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
            let motive = unknown_expected(check.checker(), node)?;
            let writes = crate::writes::writing_part(
                check,
                node,
                (Some(motive), Some(Begins::WhereTheRowsTake)),
                |check| scrutinee_of_match(check, scrutinee, branches),
                |check, walked, asked| match_on(check, node, scrutinee, branches, walked, asked),
            )?;
            match writes {
                Some(typed) => Ok(typed),
                None => match_(check, node, scrutinee, branches, motive),
            }
        }
        Expression::Block { items, has_value } => {
            let writes = crate::writes::writing_part(
                check,
                node,
                (None, Some(Begins::Here)),
                |_| Ok(()),
                |check, (), asked| block(check, node, items, has_value, Some(asked)),
            )?;
            match writes {
                Some(typed) => Ok(typed),
                None => block(check, node, items, has_value, None),
            }
        }
        Expression::Tuple { entries } => tuple_of_its_fields(check, node, entries),
        Expression::Literal { kind, literal } => {
            crate::operators::literals::literal(check, node, (kind, literal), None)
        }
        Expression::Operation { operands, .. } => crate::operators::operation::operation(
            check,
            node,
            operands,
            None,
            crate::operators::operation::Read::Value,
        ),
        Expression::Array { item, count } => {
            crate::operators::literals::repeated(check, node, item, count)
        }
        // A list has no type of its own: it waits for the one expected
        // of it.
        Expression::List { .. } => {
            let expected = unknown_expected(check.checker(), node)?;
            Ok(check_against(check, node, expected)?)
        }
        // `function () { body }` where nothing is expected is a function
        // with no value (`language/syntax.md`, Functions).
        Expression::Lambda { parameters, .. } if parameters.is_empty() => {
            function(check, node, None, Before::Nothing, Awaited::default())
                .map(|written| written.typed)
        }
        Expression::Lambda { .. } => Err(check.checker.error_found_by(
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
        } => {
            crate::loops::join_point::loop_(check, node, (name, invariants, unbounded, body), None)
        }
        Expression::Constructor { .. } => Err(check.checker.error(
            Code::ConstructorWithoutType,
            at_node(node),
            Message::new(""),
        )),
        Expression::Name(_)
        | Expression::Sort
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Error => Err(not_built(
            &mut check.checker,
            node,
            "this form",
            "syntax.md#grammar",
        )),
    }
}

// tidy(decides expression_hole): a `_` walked against a type: a hole or a request
// tidy(decides expression_marked): sends a marked node to `marking`
pub(crate) fn check_form<'s>(
    check: &mut Walking<'s>,
    node: Node,
    expected: Expected,
) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    // A lambda, a constructor, a tuple and a list read the type expected
    // of them: where it waits on an unknown, so does their walk.
    let source = statement.type_source(node);
    let takes_its_type = source.needs_the_type_expected();
    let lambda = match source {
        TypeSource::Lambda => true,
        TypeSource::Constructor { .. }
        | TypeSource::Tuple
        | TypeSource::List
        | TypeSource::Named
        | TypeSource::Own
        | TypeSource::Hole
        | TypeSource::Literal { .. }
        | TypeSource::Array
        | TypeSource::EndsIn
        | TypeSource::Arithmetic(_) => false,
    };
    if takes_its_type
        && let Some(on) = check
            .checker
            .rules
            .converting()
            .waits_on(expected.type_())?
    {
        let step = Step::Check { node, expected };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    // A lambda whose binder is of a type not known yet waits for what its
    // statement fixes, and is walked at its end whatever is left open
    // (`function.rs`, The environment of a lambda).
    if lambda && let Some(on) = crate::functions::function::open_binder(check, expected)? {
        let step = Step::Check { node, expected };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    if let Some(member) = named_member(&mut check.checker, node)?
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
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        expected.type_(),
    )? == luminus_checker_asking::shapes::Kind::Sort
        && let Some(some) = crate::construction::some::formed(check, node)?
    {
        stand_at(check.tokens().checker, at_node(node));
        return checked(&mut check.tokens(), node, some, expected);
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
                    Marking::Kind(_, function_node) if written_with_its_body(statement, function_node)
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
            let kind = expected_kind(&mut check.checker.rules, expected)?;
            let written = function(
                check,
                node,
                kind,
                Before::Expected(expected.type_()),
                Awaited::default(),
            )?;
            checked(&mut check.tokens(), node, written.typed, expected)
        }
        Expression::Constructor { name } => {
            construct(check, node, expected, Which::Name(name), None)
        }
        Expression::Operand { primary, postfixes }
            if statement.expression(primary).constructor().is_some() =>
        {
            construct_called(check, node, (primary, postfixes), expected)
        }
        Expression::Match {
            scrutinee,
            branches,
        } => {
            let writes = crate::writes::writing_part(
                check,
                node,
                (Some(expected), Some(Begins::WhereTheRowsTake)),
                |check| scrutinee_of_match(check, scrutinee, branches),
                |check, walked, asked| match_on(check, node, scrutinee, branches, walked, asked),
            )?;
            match writes {
                Some(typed) => Ok(typed),
                None => match_(check, node, scrutinee, branches, expected),
            }
        }
        Expression::Hole => {
            match hole(
                &mut lend!(check, Tokens),
                &mut check.statement_walk,
                node,
                Some(expected),
            )? {
                Ok(typed) => Ok(typed),
                Err((on, expected)) => {
                    let step = Step::Check { node, expected };
                    postpone(check, step, Some(expected), on, at_node(node))
                }
            }
        }
        Expression::Block { items, has_value } => {
            let writes = crate::writes::writing_part(
                check,
                node,
                (Some(expected), Some(Begins::Here)),
                |_| Ok(()),
                |check, (), asked| block(check, node, items, has_value, Some(asked)),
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
        } => crate::loops::join_point::loop_(
            check,
            node,
            (name, invariants, unbounded, body),
            Some(expected),
        ),
        Expression::Tuple { entries } => tuple(check, node, entries, expected),
        // A tuple type is a type: where the type expected is no sort, a
        // value is asked (`language/syntax.md`, Tuple types).
        Expression::TupleType { .. }
            if !may_be_sort(&mut check.checker.rules, expected.type_())? =>
        {
            Err(check.checker.error(
                Code::TupleTypeWhereValueIsExpected,
                at_node(node),
                Message::new("a value of the type expected is asked here"),
            ))
        }
        Expression::Literal { kind, literal } if kind.takes_the_type_expected() => {
            crate::operators::literals::literal(check, node, (kind, literal), Some(expected))
        }
        Expression::List { items } => {
            let listed = crate::operators::literals::VectorItems::Listed(items.collect());
            if let Some(vector) = crate::operators::literals::vector(check, node, listed, expected)?
            {
                return Ok(vector);
            }
            match crate::places::arrays::list(check, node, items, expected)? {
                Some(array) => Ok(array),
                None => crate::operators::literals::list(check, items, expected),
            }
        }
        Expression::Array { item, count } => {
            let repeated = crate::operators::literals::VectorItems::Repeated { item, count };
            if let Some(vector) =
                crate::operators::literals::vector(check, node, repeated, expected)?
            {
                return Ok(vector);
            }
            match crate::places::arrays::repeated(check, node, item, count, expected)? {
                Some(array) => Ok(array),
                None => check_inferred(check, node, expected),
            }
        }
        Expression::Operation { operands, .. } => crate::operators::operation::operation(
            check,
            node,
            operands,
            Some(expected),
            crate::operators::operation::Read::Value,
        ),
        Expression::Marked { .. } if matches!(marking(statement, node), Marking::Constant(_)) => {
            computed(
                check,
                node,
                marking(statement, node).operand(node),
                Some(expected),
            )
        }
        Expression::Marked { .. } => marked_against(check, node, expected),
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Type { .. }
        | Expression::FunctionType { .. }
        | Expression::Error => check_inferred(check, node, expected),
    }
}

/// A marked form against the type expected, inferred and compared. A
/// kind mark asks for its kind (`language/theory.md`, Where marks are
/// written): where the type expected is a function type of another kind,
/// the comparison that refuses is the mark's, and a mismatch said at the
/// form names it (`CheckAsked`), as where it is asked again once
/// owed. O(1) beside the walk.
fn marked_against(check: &mut Walking<'_>, node: Node, expected: Expected) -> Stopping<Typed> {
    let Marking::Kind(kind, _) = marking(check.checker.here.statement(), node) else {
        return check_inferred(check, node, expected);
    };
    let asked = kind_asked(check.checker(), node, Some(kind), expected)?;
    luminus_structures::setting::with(check, asked, |check| check_inferred(check, node, expected))
}

/// Whether a node is a `function` written with its signature and its
/// body, and no lambda.
fn written_with_its_body(statement: Statement<'_>, node: Node) -> bool {
    match statement.expression(node).function() {
        Some(FunctionWritten::Function { .. }) => true,
        Some(FunctionWritten::Lambda { .. } | FunctionWritten::Type { .. }) | None => false,
    }
}

/// `constant e`: the checker computes `e`. Where code runs it is bound in
/// front of its statement as a constant, which the rules ask to be closed
/// and to come to a value form (`luminus_rules`, `constant.rs`); where
/// nothing runs, in what the checker computes already and at the top
/// level, it changes nothing (`language/values.md`, One modality). Before
/// a type it stands only at the head of the type of a binder (LUS2018),
/// which is judged where the type of `e` is known
/// (`Typing::computes_no_type`).
// tidy(decides typing_computed): `constant e` where code runs, bound in front of its statement
fn computed(
    check: &mut Walking<'_>,
    node: Node,
    operand: Node,
    expected: Option<Expected>,
) -> Stopping<Typed> {
    let began = check.checker.rules.counting().began();
    let walk = |check: &mut Walking<'_>| match expected {
        Some(expected) => check_against(check, operand, expected),
        None => infer(check, operand),
    };
    let runs = crate::front::bound_in_front::constant_in_front(&mut check.tokens());
    let typed = if runs {
        luminus_rules::Typing::computed(check, walk)?
    } else {
        walk(check)?
    };
    stand_at(check.tokens().checker, at_node(node));
    check.typing().computes_no_type(typed.type_())?;
    if !runs {
        check.checker.rules.counting().began_unused(began)?;
        return Ok(typed);
    }
    // A part read once a later part of its statement gave its type is
    // walked in the place kept for it in front of its statement
    // (`luminus_checker_tokens`, `waiting.rs`, `place_written`), where the
    // constant is bound as anywhere else.
    match bound_in_front::constant(check, node, began, typed)?.answer() {
        Some(name) => Ok(name),
        None => Err(bound_in_front::no_statement_takes(
            check.checker(),
            node,
            "a `constant`",
            "values.md#constants-and-keys",
        )),
    }
}

/// Whether a number is expected, `Natural` or `Integer`. Where the type
/// expected is not known yet none is: the form's own type fits it, and
/// fixes it (`checked`). O(the head of the type).
// tidy(waits answered_now): a solution of the type expected to a number: the form is read as no
// number, and its own type then fixes the unknown
fn number_expected(rules: &mut luminus_rules::Check<'_>, wanted: Value) -> Stopping<bool> {
    use luminus_checker_state::waited::Waited;
    Ok(matches!(
        rules
            .converting()
            .numeric(wanted)
            .refused_as_none()
            .answered_now()?,
        Some(Some(
            luminus_rules::Numeric::Natural | luminus_rules::Numeric::Integer
        ))
    ))
}

/// A form whose type is found, against the type expected: the two fit.
/// Apart from `check_form`, whose frame the walk nests on.
#[inline(never)]
// tidy(waits answered_now): a solution of the type expected to a some-type: the form is not packed,
// and its own type then fixes the unknown
fn check_inferred(check: &mut Walking<'_>, node: Node, expected: Expected) -> Stopping<Typed> {
    // Where some value of a type is expected, a value of the full type
    // is packed, and where a number is, a word is read: the part then
    // stands in the rule that takes it, so it is walked apart.
    let wanted = expected.type_();
    // A type expected not known yet is no some-type: the form's own type
    // fits it, and fixes it (`checked`).
    let read = match Waited::answered_now(luminus_checker_tokens::moves::mend::pieces::fields(
        check.checker(),
        wanted,
    ))? {
        Some(Some(_)) => true,
        Some(None) | None => number_expected(&mut check.checker.rules, wanted)?,
    };
    let typed = if read {
        let walked = luminus_rules::Typing::part_apart(check, |check| infer(check, node))?;
        if crate::construction::some::packs(&mut check.asking(), walked.type_(), wanted)? {
            // A value of the full type where some value of the type
            // is expected.
            return crate::construction::some::packed(&mut check.tokens(), node, walked, expected);
        }
        match crate::operators::operation::read_as_number(check, node, walked, expected)? {
            // An integer of a fixed type where a number is expected.
            Ok(read) => return Ok(read),
            Err(walked) => walked,
        }
    } else {
        infer_meeting(check, node, Some(expected))?
    };
    stand_at(check.tokens().checker, at_node(node));
    checked(&mut check.tokens(), node, typed, expected)
}

/// Whether a type is a sort, or may become one: one that waits on an
/// unknown or on a variable.
// tidy(decides shape): a type that is a sort or may become one: an unknown or a call that waits
fn may_be_sort(rules: &mut luminus_rules::Check<'_>, type_: Value) -> Stopping<bool> {
    let weak = rules.converting().weak_head(type_)?;
    Ok(match rules.typing().shape(weak)?.0 {
        Shape::Sort(..) | Shape::Unknown { .. } | Shape::Neutral(_) => true,
        Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Tuple(_)
        | Shape::Rigid(..)
        | Shape::Constructed(..)
        | Shape::Local(_)
        | Shape::Literal(_) => false,
    })
}
