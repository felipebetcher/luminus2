//! The walk over an expression of the source.
//!
//! `infer` gives the term of an expression and its type; `check_against`
//! gives its term where its type is expected. Neither holds a rule: each
//! form asks the rule of the kernel for it (`luminus_kernel`, `typing.rs`)
//! and gives the rule the type of each part by walking that part here,
//! writing its term on the way. What a rule refuses is blamed on the node
//! of the form that asked it.
//!
//! The entries of a call, of a constructor, of a tuple, of a lambda and
//! of a pattern are read in one place (`call.rs`), and a binder they
//! leave out is an unknown that the end of its statement fills
//! (`unify.rs`). A step that reads the head of a type that is not known
//! yet, a lambda, a constructor or a tuple against the type expected, a
//! field, a call or a `match` on a value, is kept and taken up when the
//! type is (`walk.rs`): it asks first whether the type waits, so it is
//! entered again from its start with nothing walked.
//!
//! A part that a rule looks at or gives to a binder, and that gives a new
//! value, is bound in front of the statement in work (`front.rs`). A term written
//! before such a name is bound is raised by the writer where it is used
//! (`luminus_kernel`, `Writing::raise`). A function given whole as a field
//! of a record in the value of a top-level definition is written as a
//! member of the block (`lifted`).
//!
//! The walk says where each node stands (`Check::at`) before the rule
//! that reads it, and announces as a subject what it walks before the
//! rule that takes it: the function of a call, a value a field is read
//! of, a scrutinee, a value a pattern opens. The rules count the uses
//! from that (`luminus_kernel`, `count.rs`), and `usage.rs` writes what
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
//! the value read is the content (`read_at`, `front::taken_apart`). Each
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

use luminus_diagnostics::{Code, Message, Value as Named};

use luminus_kernel::{
    Argument, Asked, Binds, Expected, Fresh, Refusal, Shape, Sign, Standing, Subject, Typed, Value,
};
use luminus_syntax::{Children, Expression, Node, NodeKind, Postfix, Token};
use luminus_terms::{Class, Kind, Member, Read, Target, Unknown};

use crate::call::{Callee, Entries, One, argument, hole, read_entries};
use crate::casts::{cast_where_equal, transport};
use crate::constructors::{Which, construct, construct_numbered, former_applied};
use crate::elaboration::{Ck, Elab, Stop, blame, node as at_node, token as at_token};
use crate::extension::{Stage, Table};
use crate::front::{self, named};
use crate::functions::{Before, function, lambda};
use crate::marks::{Marking, marking};
use crate::names::{At, Stands};
use crate::places::{Place, Root, Step as PlaceStep};
use crate::resolve::{Resolved, bare, close_in_scope, resolve, untyped};
use crate::roles::Role;
use crate::statements::{Writing, block};
use crate::tuples::{tuple, tuple_of_its_fields, tuple_type};
use crate::unify::fits;
use crate::unknowns::Purpose;
use crate::walk::{Step, postpone};
use luminus_kernel::Escape;

pub(crate) fn text(name: &str) -> Named {
    Named::Text(name.to_owned())
}

/// The error of a form the compiler does not build yet (LUS9004), with
/// the section of `language/` that states its rule, as `file.md#anchor`
/// (`luminus_cli/tests/structure.rs` reads each against the headings).
pub(crate) fn not_built(
    check: &mut Ck<'_>,
    node: Node,
    what: &'static str,
    section: &'static str,
) -> Stop {
    check.run_mut().error(
        Code::NotBuiltYet,
        at_node(node),
        Message::new("the compiler does not build {what} yet ({section})")
            .with("what", text(what))
            .with("section", text(section)),
    )
}

pub(crate) fn escaped(escape: Escape) -> Stop {
    match escape {
        Escape::Waits(unknown) => Stop::Refusal(Refusal::Stuck(unknown)),
        Escape::Wrong(wrong) => wrong.into(),
        Escape::OutOfScope | Escape::Occurs => luminus_kernel::Wrong::Malformed.into(),
    }
}

/// The rule of a hole at a type a rule asked, and what the unknown
/// stands for: its role, and where it is blamed.
pub(crate) fn unknown_at(
    check: &mut Ck<'_>,
    expected: Expected<Unknown>,
    at: At,
    role: Purpose,
) -> Elab<(Unknown, Typed<Unknown>)> {
    let (unknown, typed) = check.hole(expected)?;
    let computed = check.computed_here();
    let run = check.run_mut();
    let place = run.place(at);
    let entry = run.unknowns.entry_mut(unknown);
    (entry.role, entry.place, entry.computed) = (role, place, computed);
    Ok((unknown, typed))
}

/// A type left to be found, at a node: an unknown that is some type.
pub(crate) fn unknown_type(check: &mut Ck<'_>, at: At) -> Elab<Typed<Unknown>> {
    let (unknown, typed) = check.type_hole()?;
    let run = check.run_mut();
    let place = run.place(at);
    run.unknowns.entry_mut(unknown).place = place;
    Ok(typed)
}

/// A type left to be found, as the type a part is checked against.
pub(crate) fn unknown_expected(check: &mut Ck<'_>, node: Node) -> Elab<Expected<Unknown>> {
    let typed = unknown_type(check, at_node(node))?;
    Ok(check.as_expected(&typed)?)
}

/// Says where what is walked next stands, for the count of uses.
pub(crate) fn stand_at(check: &mut Ck<'_>, at: crate::names::At) {
    let run = check.run_mut();
    run.standing_at = at;
    let place = run.place(at);
    check.at(Some(place));
}

/// An expression, typed.
pub(crate) fn infer<'s>(check: &mut Ck<'s>, node: Node) -> Elab<Typed<Unknown>> {
    stand_at(check, at_node(node));
    check
        .nested(|check| infer_form(check, node))
        .map_err(|stop| blame(check, stop, at_node(node)))
}

/// An expression typed at the type expected.
pub(crate) fn check_against<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    stand_at(check, at_node(node));
    check
        .nested(|check| check_form(check, node, expected))
        .map_err(|stop| blame(check, stop, at_node(node)))
}

/// The term of an expression that stands where a type is written, and the
/// type of that term, which its rule asks to be a sort. A `_` there is a
/// type left to be found.
pub(crate) fn written_type(check: &mut Ck<'_>, node: Node) -> Elab<Typed<Unknown>> {
    if let Expression::Hole = check.run().statement.expression(node) {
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
pub(crate) fn type_form(check: &mut Ck<'_>, node: Node) -> Elab<Typed<Unknown>> {
    // A tuple of values is no type (`language/syntax.md`, Tuple types).
    if let Expression::Tuple { .. } = check.run().statement.expression(node) {
        return Err(check.run_mut().error(
            Code::TupleValueWhereTypeIsExpected,
            at_node(node),
            Message::new("a field of a tuple type is `name: type`"),
        ));
    }
    // A comparison where a type is written is its proposition.
    if let Expression::Operation {
        level: luminus_syntax::Level::Comparison,
        operands,
    } = check.run().statement.expression(node)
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

fn infer_form<'s>(check: &mut Ck<'s>, node: Node) -> Elab<Typed<Unknown>> {
    crate::extension::found(check, node)
}

/// The rules of the core that find the type of each form of the source,
/// asked through the table (`extension::found`), and the refusal of a
/// form none of them takes.
pub(crate) const FINDS: Table = Table::of("core")
    .finds(
        NodeKind::Operand,
        "an operand and its postfixes",
        operand_found,
    )
    .finds(NodeKind::Name, "a name", name_found)
    .finds(NodeKind::Sort, "`Type`", sort_found)
    .finds(NodeKind::Marked, "a sort marked", marked_sort_found)
    .finds(NodeKind::Marked, "a marked operand", marked_found)
    .finds(NodeKind::Binders, "a tuple type", tuple_type_found)
    .finds(
        NodeKind::SelfType,
        "`Self` in a `type` a block binds",
        self_type_closed_found,
    )
    .finds(NodeKind::SelfType, "`Self` in a `type`", self_type_found)
    .finds(NodeKind::SelfType, "`Self` out of a `type`", no_self_type)
    .finds(
        NodeKind::SelfValue,
        "`self` in a function that is a join point",
        self_join_found,
    )
    .finds(
        NodeKind::SelfValue,
        "`self` in a function a block binds",
        self_value_closed_found,
    )
    .finds(
        NodeKind::SelfValue,
        "`self` in a function",
        self_value_found,
    )
    .finds(
        NodeKind::SelfValue,
        "`self` out of a function",
        no_self_value,
    )
    .finds(NodeKind::Hole, "a hole", hole_found)
    .finds(NodeKind::Type, "a `type` that nothing binds", type_found)
    .finds(NodeKind::Function, "a function", function_found)
    .finds(NodeKind::Match, "a `match`", match_found)
    .finds(NodeKind::Block, "a block", block_found)
    .finds(NodeKind::Tuple, "a tuple of its fields", tuple_found)
    .finds(NodeKind::Number, "a number", number_found)
    .finds(NodeKind::Float, "a float", float_found)
    .finds(NodeKind::String, "a string", string_found)
    .finds(NodeKind::Product, "an operation", operation_found)
    .finds(NodeKind::Sum, "an operation", operation_found)
    .finds(NodeKind::Comparison, "an operation", operation_found)
    .finds(NodeKind::Array, "a value repeated", array_found)
    .finds(
        NodeKind::List,
        "a list, at the type it waits for",
        list_found,
    )
    .finds(
        NodeKind::Lambda,
        "a lambda, which has no type of its own",
        lambda_found,
    )
    .finds(NodeKind::Loop, "a loop", loop_found)
    .finds(
        NodeKind::Constructor,
        "a constructor, which has no type of its own",
        constructor_found,
    )
    .finds(
        NodeKind::UnnamedConstructor,
        "a constructor, which has no type of its own",
        constructor_found,
    )
    .otherwise_found("a form not built", not_built_found);

fn operand_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Operand { primary, postfixes } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    operand(
        check,
        node,
        primary,
        postfixes,
        crate::operators::Read::Value,
    )
    .map(Some)
}

fn name_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Name(name) = check.run().statement.expression(node) else {
        return Ok(None);
    };
    mention(check, node, name).map(Some)
}

fn sort_found(check: &mut Ck<'_>, _: Node) -> Written {
    sort(check, None, false).map(Some)
}

fn marked_sort_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Marking::Sort(class, lowest, _) = marking(check.run().statement, node) else {
        return Ok(None);
    };
    sort(check, class, lowest).map(Some)
}

fn marked_found(check: &mut Ck<'_>, node: Node) -> Written {
    let statement = check.run().statement;
    match marking(statement, node) {
        Marking::Kind(kind, function_node) => {
            function(check, function_node, Some(kind), Before::Nothing)
                .map(|written| Some(written.typed))
        }
        Marking::Constant(operand) => computed(check, node, operand, None).map(Some),
        // A `type` that nothing binds, marked with its class.
        Marking::Type(class, operand) => {
            crate::local::unbound_type(check, Some(class), operand).map(Some)
        }
        // A mark that changes nothing is the type it stands on.
        Marking::Holding {
            class,
            constant: false,
            operand,
        } => {
            let typed = match statement.expression(operand) {
                Expression::Hole => written_type(check, operand)?,
                _ => infer(check, operand)?,
            };
            if !matches!(check.weak_head(typed.type_())?, Value::Sort(..)) {
                return Err(holding_out_of_place(check, node));
            }
            let type_ = check.value(&typed)?;
            stand_at(check, at_node(node));
            check.mark_inside(class, type_)?;
            Ok(Some(typed))
        }
        Marking::Holding { .. } => Err(holding_out_of_place(check, node)),
        Marking::Plain | Marking::Sort(..) => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

fn tuple_type_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::TupleType { binders } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    let binders: Vec<Node> = binders.collect();
    tuple_type(check, &binders).map(Some)
}

fn self_type_closed_found(check: &mut Ck<'_>, node: Node) -> Written {
    if check.run().scoped.self_closed().is_none() {
        return Ok(None);
    }
    let subject = check.subject();
    crate::local::self_called(check, node, None, subject).map(Some)
}

fn self_type_found(check: &mut Ck<'_>, _: Node) -> Written {
    match check.run().scoped.self_type() {
        Some(former) => own(check, former).map(Some),
        None => Ok(None),
    }
}

/// `Self` names a `type` only in its body.
fn no_self_type(check: &mut Ck<'_>, node: Node) -> Written {
    Err(check.run_mut().error(
        Code::UnknownName,
        at_node(node),
        Message::new("no `Self` is in scope here: it names a `type` in its body"),
    ))
}

fn self_join_found(check: &mut Ck<'_>, _: Node) -> Written {
    match crate::loops::self_join(check) {
        Some(join) => Ok(Some(check.variable(Fresh::NEW, join)?)),
        None => Ok(None),
    }
}

fn self_value_closed_found(check: &mut Ck<'_>, node: Node) -> Written {
    if check.run().scoped.self_value_closed().is_none() {
        return Ok(None);
    }
    let (member, closed) = self_with_closed(check)?;
    let subject = check.subject();
    crate::local::member_at(check, node, (member, &closed), None, subject).map(Some)
}

fn self_value_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Some(member) = check.run().scoped.self_value() else {
        return Ok(None);
    };
    crate::root_module::named_inside(check, member, at_node(node));
    own(check, member).map(Some)
}

/// `self` names a function only in its body.
fn no_self_value(check: &mut Ck<'_>, node: Node) -> Written {
    Err(check.run_mut().error(
        Code::UnknownName,
        at_node(node),
        Message::new("no `self` is in scope here: it names a function in its body"),
    ))
}

fn hole_found(check: &mut Ck<'_>, node: Node) -> Written {
    hole(check, node, None).map(Some)
}

fn type_found(check: &mut Ck<'_>, node: Node) -> Written {
    crate::local::unbound_type(check, None, node).map(Some)
}

fn function_found(check: &mut Ck<'_>, node: Node) -> Written {
    function(check, node, None, Before::Nothing).map(|written| Some(written.typed))
}

fn match_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Match {
        scrutinee,
        branches,
    } = check.run().statement.expression(node)
    else {
        return Ok(None);
    };
    let motive = unknown_expected(check, node)?;
    let writes = crate::loops::writing_part(check, node, (Some(motive), true), |check, asked| {
        match_(check, node, scrutinee, branches, asked)
    })?;
    match writes {
        Some(typed) => Ok(Some(typed)),
        None => match_(check, node, scrutinee, branches, motive).map(Some),
    }
}

fn block_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Block { items, has_value } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    let writes = crate::loops::writing_part(check, node, (None, true), |check, asked| {
        block(check, node, items, has_value, Some(asked))
    })?;
    match writes {
        Some(typed) => Ok(Some(typed)),
        None => block(check, node, items, has_value, None).map(Some),
    }
}

fn tuple_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Tuple { entries } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    tuple_of_its_fields(check, node, entries).map(Some)
}

fn number_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Number(token) = check.run().statement.expression(node) else {
        return Ok(None);
    };
    crate::literals::number(check, node, token, None, false).map(Some)
}

fn float_found(check: &mut Ck<'_>, node: Node) -> Written {
    crate::literals::float(check, node, None).map(Some)
}

fn string_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::String(token) = check.run().statement.expression(node) else {
        return Ok(None);
    };
    crate::literals::string(check, node, token).map(Some)
}

fn operation_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Operation { operands, .. } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    crate::operators::operation(check, node, operands, None, crate::operators::Read::Value)
        .map(Some)
}

fn array_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Array { item, count } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    crate::literals::repeated(check, node, item, count).map(Some)
}

/// A list has no type of its own: it waits for the one expected of it.
fn list_found(check: &mut Ck<'_>, node: Node) -> Written {
    let expected = unknown_expected(check, node)?;
    check_against(check, node, expected).map(Some)
}

fn lambda_found(check: &mut Ck<'_>, node: Node) -> Written {
    Err(check.run_mut().error(
        Code::CannotInfer,
        at_node(node),
        Message::new("nothing gives the type of this function: write the types of its binders"),
    ))
}

fn loop_found(check: &mut Ck<'_>, node: Node) -> Written {
    let Expression::Loop {
        name,
        invariants,
        unbounded,
        body,
    } = check.run().statement.expression(node)
    else {
        return Ok(None);
    };
    crate::loops::loop_(check, node, (name, invariants, unbounded, body), None).map(Some)
}

fn constructor_found(check: &mut Ck<'_>, node: Node) -> Written {
    Err(check.run_mut().error(
        Code::ConstructorWithoutType,
        at_node(node),
        Message::new(""),
    ))
}

fn not_built_found(check: &mut Ck<'_>, node: Node) -> Written {
    Err(not_built(check, node, "this form", "syntax.md#grammar"))
}

/// The member `self` names inside a function a block binds that is a
/// member of its own, with the binders it is applied to first.
fn self_with_closed(check: &Ck<'_>) -> Elab<(Member, Vec<crate::signatures::Item>)> {
    let scoped = &check.run().scoped;
    scoped
        .self_value()
        .zip(scoped.self_value_closed().cloned())
        .ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// A mark that changes a class, out of the head of the type of a binder
/// or of a field of a result tuple (LUS2018).
fn holding_out_of_place(check: &mut Ck<'_>, node: Node) -> crate::elaboration::Stop {
    check.run_mut().error(
                Code::MarkDoesNotFit,
                at_node(node),
                Message::new(
                    "a mark that changes a class stands at the head of the type of a binder or of a field of a result tuple",
                ),
            )
}

/// The rules of the core: each form of the source where a type is
/// expected of it, the rule of a part where a `Content` is expected,
/// and a form no rule writes, found and fitted (`extension.rs`). The
/// walk that asks them is `extension::written`, which names no form.
pub(crate) const RULES: Table = Table::of("core")
    // A lambda, a constructor and a tuple read the type expected of them:
    // where it waits on an unknown, so does their walk.
    .writes_at(Stage::First, NodeKind::Lambda, "waits for its type", waits)
    .writes_at(
        Stage::First,
        NodeKind::Constructor,
        "waits for its type",
        waits,
    )
    .writes_at(
        Stage::First,
        NodeKind::UnnamedConstructor,
        "waits for its type",
        waits,
    )
    .writes_at(Stage::First, NodeKind::Tuple, "waits for its type", waits)
    .writes_at(Stage::First, NodeKind::List, "waits for its type", waits)
    .writes_at(
        Stage::First,
        NodeKind::Operand,
        "a constructor called waits for its type",
        constructor_waits,
    )
    .writes_at(
        Stage::First,
        NodeKind::Name,
        "a function standing unapplied",
        named_unapplied,
    )
    .writes_at(
        Stage::First,
        NodeKind::Operand,
        "a function standing unapplied",
        named_unapplied,
    )
    .expects(
        Role::Content,
        "a value where its content is expected",
        initialized,
    )
    .writes(
        NodeKind::Lambda,
        "a lambda in a body lifted",
        lifted_lambda_rule,
    )
    .writes(NodeKind::Lambda, "a lambda", lambda_rule)
    .writes(
        NodeKind::Function,
        "a function in a body lifted",
        lifted_function_rule,
    )
    .writes(
        NodeKind::Function,
        "a function of the kind expected",
        function_rule,
    )
    .writes(
        NodeKind::Marked,
        "a function of a kind in a body lifted",
        lifted_marked_rule,
    )
    .writes(NodeKind::Marked, "`constant e`", constant_rule)
    .writes(
        NodeKind::Constructor,
        "a value by the name of its constructor",
        constructor_rule,
    )
    .writes(
        NodeKind::UnnamedConstructor,
        "a value by the constructor with no name",
        unnamed_rule,
    )
    .writes(
        NodeKind::Operand,
        "a constructor called",
        constructor_called_rule,
    )
    .writes(NodeKind::Match, "a `match`", match_rule)
    .writes(NodeKind::Hole, "a hole", hole_rule)
    .writes(NodeKind::Block, "a block", block_rule)
    .writes(NodeKind::Loop, "a loop", loop_rule)
    .writes(NodeKind::Tuple, "a tuple", tuple_rule)
    .writes(
        NodeKind::Binders,
        "a tuple type where a value is expected",
        tuple_type_rule,
    )
    .writes(NodeKind::Number, "a number", number_rule)
    .writes(NodeKind::Float, "a float", float_rule)
    .writes(NodeKind::List, "a list", list_rule)
    .writes(NodeKind::Product, "an operation", operation_rule)
    .writes(NodeKind::Sum, "an operation", operation_rule)
    .writes(NodeKind::Comparison, "an operation", operation_rule)
    .otherwise("a part whose type is found, fitted", inferred_rule);

/// What a rule of a part answers: the part, or none where it is not the
/// rule's to write.
type Written = Elab<Option<Typed<Unknown>>>;

fn check_form<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    crate::extension::written(check, node, expected)
}

/// A part that reads the type expected of it waits where that type
/// waits on an unknown.
fn waits(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Some(on) = check.waits_on(expected.type_())? else {
        return Ok(None);
    };
    let step = Step::Check { node, expected };
    postpone(check, step, Some(expected), on, at_node(node)).map(Some)
}

/// A constructor called reads the type expected of it, as `waits`.
fn constructor_waits(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    if !constructor_called(check, node) {
        return Ok(None);
    }
    waits(check, node, expected)
}

/// Whether an operand is a constructor and what follows it.
fn constructor_called(check: &Ck<'_>, node: Node) -> bool {
    let statement = check.run().statement;
    matches!(
        statement.expression(node),
        Expression::Operand { primary, .. }
            if matches!(statement.expression(primary), Expression::Constructor { .. })
    )
}

/// A name or a path of a member, standing unapplied where a function is
/// expected (`unapplied`).
fn named_unapplied(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    match named_member(check, node)? {
        Some(member) => unapplied(check, node, member, expected),
        None => Ok(None),
    }
}

fn lifted_lambda_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Lambda { parameters, body } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    if !lifts(check) {
        return Ok(None);
    }
    lifted_lambda(check, node, parameters, body, expected).map(Some)
}

fn lambda_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Lambda { parameters, body } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    lambda(check, node, parameters, body, expected).map(Some)
}

fn lifted_function_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    if !matches!(
        check.run().statement.expression(node),
        Expression::Function { body: Some(_), .. }
    ) || !lifts(check)
    {
        return Ok(None);
    }
    lifted_function(check, node, node, None, expected).map(Some)
}

/// A function with its binders written, its result too and no kind
/// written, is of the kind of the type expected, as a lambda is
/// (`language/theory.md`, Three kinds of function).
fn function_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    if !matches!(
        check.run().statement.expression(node),
        Expression::Function {
            body: Some(_),
            result: Some(_),
            ..
        }
    ) {
        return Ok(None);
    }
    let kind = expected_kind(check, expected)?;
    let written = function(check, node, kind, Before::Expected(expected.type_()))?;
    checked(check, node, written.typed, expected).map(Some)
}

/// A function marked with its kind, with its body, in a body that lifts
/// what it writes.
fn lifted_marked_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let statement = check.run().statement;
    let Marking::Kind(kind, function_node) = marking(statement, node) else {
        return Ok(None);
    };
    if !matches!(
        statement.expression(function_node),
        Expression::Function { body: Some(_), .. }
    ) || !lifts(check)
    {
        return Ok(None);
    }
    lifted_function(check, node, function_node, Some(kind), expected).map(Some)
}

fn constant_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let marked = marking(check.run().statement, node);
    if !matches!(marked, Marking::Constant(_)) {
        return Ok(None);
    }
    computed(check, node, marked.operand(node), Some(expected)).map(Some)
}

fn constructor_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Constructor { name } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    construct(check, node, expected, Which::Name(Some(name)), None).map(Some)
}

fn unnamed_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::UnnamedConstructor { entries } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    construct(check, node, expected, Which::Name(None), Some(entries)).map(Some)
}

fn constructor_called_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    if !constructor_called(check, node) {
        return Ok(None);
    }
    construct_called(check, node, expected).map(Some)
}

fn match_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Match {
        scrutinee,
        branches,
    } = check.run().statement.expression(node)
    else {
        return Ok(None);
    };
    let writes =
        crate::loops::writing_part(check, node, (Some(expected), true), |check, asked| {
            match_(check, node, scrutinee, branches, asked)
        })?;
    match writes {
        Some(typed) => Ok(Some(typed)),
        None => match_(check, node, scrutinee, branches, expected).map(Some),
    }
}

fn hole_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    hole(check, node, Some(expected)).map(Some)
}

fn block_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Block { items, has_value } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    let writes =
        crate::loops::writing_part(check, node, (Some(expected), true), |check, asked| {
            block(check, node, items, has_value, Some(asked))
        })?;
    match writes {
        Some(typed) => Ok(Some(typed)),
        None => block(check, node, items, has_value, Some(expected)).map(Some),
    }
}

fn loop_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Loop {
        name,
        invariants,
        unbounded,
        body,
    } = check.run().statement.expression(node)
    else {
        return Ok(None);
    };
    crate::loops::loop_(
        check,
        node,
        (name, invariants, unbounded, body),
        Some(expected),
    )
    .map(Some)
}

fn tuple_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Tuple { entries } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    tuple(check, node, entries, expected).map(Some)
}

/// A tuple type is a type: where the type expected is no sort, a value
/// is asked (`language/syntax.md`, Tuple types).
fn tuple_type_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    if may_be_sort(check, expected.type_())? {
        return Ok(None);
    }
    Err(check.run_mut().error(
        Code::TupleTypeWhereValueIsExpected,
        at_node(node),
        Message::new("a value of the type expected is asked here"),
    ))
}

fn number_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Number(token) = check.run().statement.expression(node) else {
        return Ok(None);
    };
    crate::literals::number(check, node, token, Some(expected), false).map(Some)
}

fn float_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    crate::literals::float(check, node, Some(expected)).map(Some)
}

fn list_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::List { items } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    crate::literals::list(check, items, expected).map(Some)
}

fn operation_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let Expression::Operation { operands, .. } = check.run().statement.expression(node) else {
        return Ok(None);
    };
    crate::operators::operation(
        check,
        node,
        operands,
        Some(expected),
        crate::operators::Read::Value,
    )
    .map(Some)
}

fn inferred_rule(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    check_inferred(check, node, expected).map(Some)
}

/// The member a name or a path stands for, read with nothing written;
/// none for a binder, a member of the block in work and any other form.
fn named_member<'s>(
    check: &mut Ck<'s>,
    node: Node,
) -> Elab<Option<(&'s std::sync::Arc<luminus_terms::Block>, Member)>> {
    let statement = check.run().statement;
    let (head, postfixes) = match statement.expression(node) {
        Expression::Name(head) => (head, None),
        Expression::Operand { primary, postfixes } => match statement.expression(primary) {
            Expression::Name(head) => (head, Some(postfixes)),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Some(postfixes) = postfixes else {
        let run = check.run_mut();
        let written = run.statement.token_text(head);
        return Ok(crate::resolve::member_named(run, written));
    };
    let mut fields = Vec::new();
    for postfix in postfixes {
        match statement.postfix(postfix) {
            Postfix::Field(name) => fields.push(name),
            _ => return Ok(None),
        }
    }
    Ok(match crate::resolve::path(check, head, &fields)? {
        Some((Stands::Member(block, member), taken)) if taken == fields.len() => {
            Some((block, *member))
        }
        _ => None,
    })
}

/// A name of a function standing unapplied where a function is expected
/// (`language/values.md`, A name standing unapplied): the lambda over
/// the binders of the type expected that calls it with each, by
/// position, its binders that write a default found as at any call. The
/// function of an operation of the prelude whose operands are of a
/// number of the table is the definition the table gives there
/// (`Accessible(Less, m)` with `m: Natural` is
/// `Accessible(NaturalLess, m)`), and waits where the type of its first
/// operand does. None where the name is checked as any other: its type
/// writes no default, or no function is expected.
///
/// Time: O(the binders of the type expected), beside the call.
pub(crate) fn unapplied<'s>(
    check: &mut Ck<'s>,
    node: Node,
    (block, member): (&'s std::sync::Arc<luminus_terms::Block>, Member),
    expected: Expected<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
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
    if let Some(operation) = crate::operators::Operation::of_member(check, block, member)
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
    let target = check.run_mut().import(block, member);
    let declared = check.declared_type_of(target)?;
    if !matches!(check.weak_head(declared)?, Value::FunctionType(_)) {
        return Ok(None);
    }
    // Whether it fits is read, and what fitting did is taken back.
    let fits = match crate::elaboration::attempt(check, |check| {
        Ok(crate::elaboration::Tried::<(), _>::GivenUp(
            check.fits(declared, wanted),
        ))
    })? {
        crate::elaboration::Tried::GivenUp(fits) => fits,
        crate::elaboration::Tried::Kept(()) => Ok(()),
    };
    // A function of another kind than the one expected is no function
    // of the type expected, called or not.
    let own = check.telescope(declared)?;
    let kinds = (check.telescope_kind(&own), check.telescope_kind(&telescope));
    let same_kind = matches!(kinds, (Ok(one), Ok(other)) if one == other);
    if !matches!(fits, Err(Refusal::Wrong(_))) || !same_kind {
        if !redirected {
            return Ok(None);
        }
        let function = crate::resolve::member(check, block, member)?;
        stand_at(check, at_node(node));
        return checked(check, node, function, expected).map(Some);
    }
    // The lambda over the binders of the type expected, which calls the
    // function: it states no kind, and takes that of the type expected.
    let depth = check.run().scope.len();
    let lambda = check.function(
        Fresh::NEW,
        expected,
        None,
        signs.len(),
        |_, _, _, _| Ok::<_, Stop>(Binds::Stated { name: None }),
        |check, _, local, mark| {
            check.run_mut().enter_marked(None, local, mark);
            stand_at(check, at_node(node));
        },
        |check, _, result| {
            // Its binders are the entries of the scope from `depth` on.
            let locals: Vec<Value<Unknown>> = check.run().scope[depth..]
                .iter()
                .map(|entry| entry.local)
                .collect();
            front::body(check, (result, None), |check| {
                let function = crate::resolve::member(check, block, member)?;
                let mut operands = Vec::new();
                for local in locals {
                    let Value::Local(local) = local else {
                        return Err(luminus_kernel::Wrong::Malformed.into());
                    };
                    let part = check.walked_apart(|check| check.variable(Fresh::NEW, local))?;
                    operands.push((None, Operand::Walked { node, part }));
                }
                let called = call_written(check, node, function, operands)?;
                checked(check, node, called, result)
            })
        },
    );
    check.run_mut().leave(depth);
    lambda.map(Some)
}

/// `constant e`: the checker computes `e`. Where code runs it is bound in
/// front of its statement as a constant, which the rules ask to be closed
/// and to come to a value form (`luminus_kernel`, `constant.rs`); where
/// nothing runs, in what the checker computes already and at the top
/// level, it changes nothing (`language/values.md`, One modality). Before
/// a type it stands only at the head of the type of a binder (LUS2018).
fn computed(
    check: &mut Ck<'_>,
    node: Node,
    operand: Node,
    expected: Option<Expected<Unknown>>,
) -> Elab<Typed<Unknown>> {
    let began = check.began();
    let walk = |check: &mut Ck<'_>| match expected {
        Some(expected) => check_against(check, operand, expected),
        None => infer(check, operand),
    };
    let runs = !matches!(
        check.standing(),
        Standing::Erased | Standing::Constant { .. }
    ) && check.run().context.any::<crate::front::Front>();
    let typed = if runs {
        check.computed(walk)?.part()
    } else {
        walk(check)?
    };
    if matches!(check.weak_head(typed.type_())?, Value::Sort(..)) {
        return Err(check.run_mut().error(
            Code::MarkDoesNotFit,
            at_node(node),
            Message::new(
                "`constant` before a type stands at the head of the type of a binder or of a result",
            ),
        ));
    }
    if !runs {
        return Ok(typed);
    }
    match front::constant(check, node, &began, typed)? {
        Ok(name) => Ok(name),
        Err(_) => Err(not_built(
            check,
            node,
            "`constant` in a part whose type was found late",
            "values.md#constants-and-keys",
        )),
    }
}

/// A form whose type is found, against the type expected: the two fit.
/// Apart from `check_form`, whose frame the walk nests on.
#[inline(never)]
fn check_inferred(
    check: &mut Ck<'_>,
    node: Node,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    // Where some value of a type is expected, a value of the full type
    // is packed, and where a number is, a word is read: the part then
    // stands in the rule that takes it, so it is walked apart.
    let wanted = expected.type_();
    let read = crate::some::fields(check, wanted)?.is_some()
        || matches!(
            check.numeric(wanted),
            Ok(luminus_kernel::Numeric::Natural | luminus_kernel::Numeric::Integer)
        );
    let typed = if read {
        let walked = check.walked_apart(|check| infer(check, node))?;
        if crate::some::packs(check, walked.type_(), wanted)? {
            // A value of the full type where some value of the type
            // is expected.
            return crate::some::packed(check, node, walked, expected);
        }
        match crate::operators::read_as_number(check, node, walked, expected)? {
            // An integer of a fixed type where a number is expected.
            Ok(read) => return Ok(read),
            Err(walked) => walked.part(),
        }
    } else {
        infer(check, node)?
    };
    stand_at(check, at_node(node));
    checked(check, node, typed, expected)
}

/// A part against the type expected, the one place where the two meet:
/// the rule fits them; else a list of cells is seen as the array
/// expected; else, where the two are one function at arguments proved
/// equal, the part is cast (`casts.rs`); else the mismatch, with where
/// the comparison says the two differ. The cast is tried only where the
/// rule refused, so a part that fits pays nothing for it.
///
/// What the meeting solved wakes the parts that waited on it, and they
/// are taken up here, before the part is given back: the part ends where
/// it meets its type, as a statement ends, so whoever reads its value
/// next reads no part of it still open that could go on (`unify.rs`,
/// `part_ends`). A `match` that read an operand still open would wait,
/// and one taken up after the loop around it went on no longer stands
/// in that loop. Only what this meeting woke: what was woken before it
/// is being taken up further out. O(1) where nothing woke.
pub(crate) fn checked(
    check: &mut Ck<'_>,
    node: Node,
    typed: Typed<Unknown>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let woken = check.run().unknowns.woken_so_far();
    let met = met(check, node, typed, expected)?;
    crate::unify::part_ends(check, woken)?;
    Ok(met)
}

/// The part as the rule, the array or the cast gives it at the type
/// expected (`checked`).
fn met(
    check: &mut Ck<'_>,
    node: Node,
    typed: Typed<Unknown>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let found = typed.type_();
    let wanted = expected.type_();
    let typed = match check.checked(typed, expected)? {
        Ok(checked) => return Ok(checked),
        Err(luminus_kernel::Mismatched(typed)) => typed,
    };
    let typed = match crate::arrays::cells_where_array(check, node, typed, expected)? {
        Ok(sized) => return Ok(sized),
        Err(typed) => typed,
    };
    // Two types that differ: one function at arguments proved equal is
    // a cast, and any other pair the mismatch.
    let sorts = (check.weak_head(found)?, check.weak_head(wanted)?);
    if !matches!(sorts, (Value::Sort(..), Value::Sort(..)))
        && let Ok(cast) = cast_where_equal(check, node, typed, wanted)?
    {
        return Ok(cast);
    }
    if let Some(message) = conversion_named(check, found, wanted) {
        return Err(check.run_mut().error(
            Code::TypeMismatch,
            at_node(node),
            Message::new(message),
        ));
    }
    // The comparison says where the two differ.
    fits(check, found, wanted, at_node(node))?;
    Err(crate::printer::mismatch(
        check,
        found,
        wanted,
        at_node(node),
    ))
}

/// A read of the cell at the address `at`, walked: `read` or `move_out`
/// by the class of what the cell holds, bound in front from `began` and
/// opened, its equation taken apart so that the value read is the
/// content.
pub(crate) fn read_at(
    check: &mut Ck<'_>,
    node: Node,
    began: &luminus_kernel::Began,
    at: Operand,
) -> Elab<Typed<Unknown>> {
    let Operand::Walked { part, .. } = &at else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let weak = check.weak_head(part.type_())?;
    let pointer = match check.shape(weak)? {
        (Shape::Rigid(of, Some(arguments)), _) if arguments.count() == 1 => check
            .run_mut()
            .role(Role::Pointer)
            .filter(|(block, member)| {
                *member == of.member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block))
            })
            .map(|_| check.argument_at(arguments, 0)),
        _ => None,
    };
    let Some(held) = pointer else {
        return Err(check.run_mut().error(
            Code::NoSuchField,
            at_node(node),
            Message::new(
                "`.dereference` names the cell an address points to, and this is no `Pointer`",
            ),
        ));
    };
    let free = matches!(check.class_of(held?)?, class if class.in_program == luminus_kernel::Answer::Yes && class.used_once == luminus_kernel::Answer::No);
    let name = if free { Role::Read } else { Role::MoveOut };
    let Some((block, member)) = check.run_mut().role(name) else {
        return Err(crate::literals::missing(
            check,
            node,
            name,
            "a read of a cell",
        ));
    };
    let function = crate::resolve::member(check, block, member)?;
    let thawed = check.run().logs.thawed.len();
    let read = call_written(check, node, function, vec![(Some("at"), at)])?;
    crate::places::known_read(check, node, (began, thawed), read)
}

/// A `T` where a `Content(T)` is expected is its `.Initialized`
/// (`language/memory.md`, A cell and its content): a value of `T`, and a
/// constructor of `T`, a literal or a call whose type only that place
/// fixes, each taken at `T`. None where no `Content` is expected, where
/// the part names a constructor of `Content`, and where it is a value of
/// the `Content` expected.
fn initialized(check: &mut Ck<'_>, node: Node, expected: Expected<Unknown>) -> Written {
    let weak = check.weak_head(expected.type_())?;
    let (Shape::Rigid(asked, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if arguments.count() != 1 {
        return Ok(None);
    }
    let Some((block, member)) = check.run_mut().role(Role::Content) else {
        return Ok(None);
    };
    let is_content = |of: luminus_kernel::Mentioned<'_>| {
        of.member == member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block))
    };
    if !is_content(asked) {
        return Ok(None);
    }
    let statement = check.run().statement;
    let constructor = match statement.expression(node) {
        Expression::Constructor { name } => Some(Some(name)),
        Expression::UnnamedConstructor { .. } => Some(None),
        Expression::Operand { primary, .. } => match statement.expression(primary) {
            Expression::Constructor { name } => Some(Some(name)),
            _ => None,
        },
        _ => None,
    };
    let takes_its_type = match constructor {
        // A constructor of `Content` names a value of it.
        Some(Some(name))
            if check
                .run()
                .constructors(Some(block), member)
                .is_some_and(|constructors| {
                    constructors.iter().any(|constructor| {
                        constructor.name.as_deref() == Some(statement.token_text(name))
                    })
                }) =>
        {
            return Ok(None);
        }
        Some(_) => true,
        None => matches!(
            statement.expression(node),
            Expression::Number(_)
                | Expression::Float(_)
                | Expression::List { .. }
                | Expression::Array { .. }
                | Expression::Tuple { .. }
        ),
    };
    if takes_its_type {
        return construct_numbered(check, node, expected, 1, move |check, asked| {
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
    let part = check.walked_apart(|check| infer(check, node))?;
    let found = check.weak_head(part.type_())?;
    if let (Shape::Rigid(of, _), _) = check.shape(found)?
        && is_content(of)
    {
        return checked(check, node, part.part(), expected).map(Some);
    }
    construct_numbered(check, node, expected, 1, move |check, asked| {
        checked(check, node, part.part(), asked)
    })
    .map(Some)
}

/// What is said where a number of the integers stands where a part or a
/// rational is expected: no number becomes one but by its conversion
/// (`language/values.md`, Literals, Parts).
fn conversion_named(
    check: &mut Ck<'_>,
    found: Value<Unknown>,
    expected: Value<Unknown>,
) -> Option<&'static str> {
    let (Ok(found), Ok(expected)) = (check.numeric(found), check.numeric(expected)) else {
        return None;
    };
    match (found, expected) {
        (luminus_kernel::Numeric::Natural, luminus_kernel::Numeric::Part) => Some(
            "a `Natural` is no part: the part of `n` above zero is `part(n)`, as in `part(n) / part(m)`",
        ),
        (
            luminus_kernel::Numeric::Natural | luminus_kernel::Numeric::Integer,
            luminus_kernel::Numeric::Rational,
        ) => Some(
            "a number of the integers is no rational: the rational of `a` is `rational(a)`, as in `rational(a) / rational(b)`",
        ),
        _ => None,
    }
}

/// A constructor called on its entries, against the type expected.
#[inline(never)]
fn construct_called(
    check: &mut Ck<'_>,
    node: Node,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let statement = check.run().statement;
    let Expression::Operand {
        primary,
        mut postfixes,
    } = statement.expression(node)
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Expression::Constructor { name } = statement.expression(primary) else {
        unreachable!("the guard saw a constructor");
    };
    match (
        postfixes.next().map(|node| statement.postfix(node)),
        postfixes.next(),
    ) {
        (Some(Postfix::Call(entries)), None) => construct(
            check,
            node,
            expected,
            Which::Name(Some(name)),
            Some(entries),
        ),
        _ => Err(not_built(
            check,
            node,
            "what follows this constructor",
            "syntax.md#inductive-types",
        )),
    }
}

/// Whether a function written here is a member of the block of its own:
/// it is given whole as a field of a constructor or of a tuple, in the
/// value of a definition at the top level. Building a record runs
/// nothing, so what such a function runs makes no action of the record
/// (`language/theory.md`, rule 6 of Rules): the field holds the name of
/// the member, which is an action or none by its own body.
fn lifts(check: &Ck<'_>) -> bool {
    check.run().scope.is_empty() && check.given_whole()
}

/// Writes a function as a member of the block: `walk` answers the type of
/// the function, as a term and as a value, and the function. The answer
/// is the mention of the member, which the field holds. What the walk
/// runs is a reason of that member alone. The member has its type from
/// here on, and its body when the statement stands.
fn lifted<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Expected<Unknown>,
    walk: impl FnOnce(&mut Ck<'s>) -> Elab<(Typed<Unknown>, Value<Unknown>, Typed<Unknown>)>,
) -> Elab<Typed<Unknown>> {
    let member = crate::definition::reserve(check, at_node(node));
    check.member_begins(member);
    check.caller_begins(member, true);
    check.signature_first();
    let walked = crate::scoped::during(check, crate::scoped::Scoped::SELF_VALUE.to(None), walk);
    check.caller_ends();
    check.member_ends();
    let run = check.run_mut();
    match walked {
        Ok((signature, type_, function)) => {
            run.writer.declare(member, &signature);
            run.logs.lifted.push((member, function));
            crate::definition::decide_by_type(check, member, type_);
            let mention = check.mention(Fresh::NEW, Target::Own(member))?;
            checked(check, node, mention, expected)
        }
        Err(stop) => {
            run.writer.failed(member);
            Err(stop)
        }
    }
}

/// A lambda as a member of the block of its own, against the type
/// expected of the field that holds it.
#[inline(never)]
fn lifted_lambda<'s>(
    check: &mut Ck<'s>,
    node: Node,
    parameters: Children<'s>,
    body: Node,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    lifted(check, node, expected, |check| {
        let signature = check.written_typed(expected.type_())?;
        let function = lambda(check, node, parameters, body, expected)?;
        Ok((signature, expected.type_(), function))
    })
}

/// A `function` with its binders written, as a member of the block of
/// its own, against the type expected of the field that holds it.
fn lifted_function(
    check: &mut Ck<'_>,
    node: Node,
    function_node: Node,
    kind: Option<Kind>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    lifted(check, node, expected, |check| {
        let writes_result = matches!(
            check.run().statement.expression(function_node),
            Expression::Function {
                result: Some(_),
                ..
            }
        );
        let kind = match kind {
            None if writes_result => expected_kind(check, expected)?,
            kind => kind,
        };
        let written = function(
            check,
            function_node,
            kind,
            Before::Expected(expected.type_()),
        )?;
        let signature = written.signature.ok_or(luminus_kernel::Wrong::Malformed)?;
        Ok((signature, written.type_, written.typed))
    })
}

/// The kind of the function type expected, where one is and its kind is
/// found: what a function that writes no kind takes.
fn expected_kind(check: &mut Ck<'_>, expected: Expected<Unknown>) -> Elab<Option<Kind>> {
    if !matches!(check.weak_head(expected.type_())?, Value::FunctionType(_)) {
        return Ok(None);
    }
    Ok(check.telescope(expected.type_())?.kind())
}

/// A sort written at a new site, with its type: the sort one level up,
/// so that a type written back from it stands at the level it has. A
/// sort written `lowest` is at the lowest level, and has no site.
pub(crate) fn sort(check: &mut Ck<'_>, class: Option<Class>, lowest: bool) -> Elab<Typed<Unknown>> {
    Ok(check.sort(Fresh::NEW, class, lowest)?)
}

/// A mention of a member of the block in work.
pub(crate) fn own(check: &mut Ck<'_>, member: Member) -> Elab<Typed<Unknown>> {
    // A definition of a cycle walked again stands for the definition
    // with a fuel there (`measure.rs`, `again_part`).
    let member = check
        .run()
        .cycles
        .renamed
        .iter()
        .find(|(of, _)| *of == member)
        .map_or(member, |(_, fueled)| *fueled);
    Ok(check.mention(Fresh::NEW, Target::Own(member))?)
}

/// A name that stands alone: a binder in scope, a name of the block in
/// work, a name of the file that an earlier statement brought, or a
/// `public` name of the prelude (`resolve.rs`).
fn mention<'s>(check: &mut Ck<'s>, node: Node, name: Token) -> Elab<Typed<Unknown>> {
    let written = check.run().statement.token_text(name);
    // A name of the expected type of a role is a role (`roles.rs`).
    if check.run().scoped.reading_role().is_some() && check.run().find(written).is_none() {
        return crate::roles::mention_in_text(check, written);
    }
    if crate::loops::loop_named(check, written).is_some() {
        return Err(crate::loops::misplaced_name(check, node, &[]));
    }
    if let Some(join) = crate::loops::label_join(check, written) {
        return Ok(check.variable(Fresh::NEW, join)?);
    }
    // The label of the function of the definition in work names the
    // definition, as `self` does there, where no binder hides it.
    if let Some((label, member)) = check.run().scoped.self_label()
        && label == written
        && check.run().find(written).is_none()
    {
        crate::root_module::named_inside(check, member, at_token(name));
        if check.run().scoped.self_value_closed().is_some() {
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
    let run = check.run_mut();
    let stands = match resolve(run, written, false) {
        Resolved::Local(local) => {
            let Value::Local(local) = local else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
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
        Some(Stands::Member(block, member)) => crate::resolve::member(check, block, *member),
        Some(Stands::Failed(failure)) => Err(untyped(run, written, Some(failure))),
        Some(Stands::Module(_)) => Err(run.error(
            Code::ModuleWhereValueIsAsked,
            at_token(name),
            Message::new("a module has no type: bind it, or reach a field"),
        )),
        None if run.program.is_root(written) => Err(run.error(
            Code::ModuleWhereValueIsAsked,
            at_token(name),
            Message::new("a root is only the head of a path"),
        )),
        None => Err(unknown_name(run, name)),
    }
}

/// A name no scope binds (LUS1004), with the names in scope close to it.
pub(crate) fn unknown_name(run: &mut crate::elaboration::Elaboration<'_>, name: Token) -> Stop {
    let written = run.statement.token_text(name);
    let close = close_in_scope(run, written);
    let message = if close.is_empty() {
        Message::new("no `{name}` is in scope here")
    } else {
        Message::new("no `{name}` is in scope here; close to it: {close}").with(
            "close",
            Named::List(close.into_iter().map(Named::Text).collect()),
        )
    };
    run.error(
        Code::UnknownName,
        at_token(name),
        message.with("name", text(written)),
    )
}

/// Whether a role is played where the walk stands, writing nothing
/// (`roles.rs`).
pub(crate) fn role_in_scope(check: &mut Ck<'_>, role: Role) -> bool {
    let run = check.run_mut();
    run.role_in_work(role).is_some() || run.role(role).is_some()
}

/// The member that plays a role, as the checker mentions it for a term it
/// writes itself, whatever the file binds the role's name to. None where
/// the run has none the file sees (`roles.rs`).
pub(crate) fn role_mention(check: &mut Ck<'_>, role: Role) -> Elab<Option<Typed<Unknown>>> {
    if let Some(member) = check.run().role_in_work(role) {
        return own(check, member).map(Some);
    }
    match check.run_mut().role(role) {
        Some((block, member)) => crate::resolve::member(check, block, member).map(Some),
        None => Ok(None),
    }
}

/// A primary and what follows it: calls, and a constructor after the type
/// that gives it.
pub(crate) fn operand<'s>(
    check: &mut Ck<'s>,
    node: Node,
    primary: Node,
    postfixes: Children<'s>,
    read: crate::operators::Read,
) -> Elab<Typed<Unknown>> {
    let statement = check.run().statement;
    if let Expression::Constructor { .. } = statement.expression(primary) {
        return Err(check.run_mut().error(
            Code::ConstructorWithoutType,
            at_node(node),
            Message::new(""),
        ));
    }
    let mut postfixes: Vec<Postfix<'s>> = postfixes.map(|node| statement.postfix(node)).collect();
    // The name of a loop in work stands only as a jump, at an end of
    // the loop (`paths.rs`, `leave`).
    if let Expression::Name(head) = statement.expression(primary)
        && crate::loops::loop_named(check, statement.token_text(head)).is_some()
    {
        let name = statement.token_text(head);
        return match crate::loops::comes_back(check, node, name, &postfixes)? {
            Some(called) => Ok(called),
            None => Err(crate::loops::misplaced_name(check, node, &postfixes)),
        };
    }
    // A name that is a root or a module is the head of a path: the
    // fields after it are steps of the path, down to a member.
    let mut reached = None;
    if let Expression::Name(head) = statement.expression(primary) {
        let fields: Vec<Token> = postfixes
            .iter()
            .map_while(|postfix| match postfix {
                Postfix::Field(name) => Some(*name),
                _ => None,
            })
            .collect();
        if let Some((stands, taken)) = crate::resolve::path(check, head, &fields)? {
            postfixes.drain(..taken);
            reached = Some(match stands {
                Stands::Member(block, member) => (block, *member),
                Stands::Module(_) => return Err(crate::resolve::no_value(check, node)),
                Stands::Failed(failure) => {
                    let run = check.run_mut();
                    let written = run.statement.token_text(head);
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
            let run = check.run_mut();
            let written = run.statement.token_text(name);
            crate::resolve::member_named(run, written)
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
    ) && statement.token_text(name) == "decide"
        && matches!(
            crate::resolve::resolve(check.run(), statement.token_text(name), false),
            crate::resolve::Resolved::Outside
        )
        && crate::resolve::bare(check.run_mut(), statement.token_text(name)).is_none()
    {
        let entries: Vec<Node> = entries.collect();
        if let [entry] = entries[..]
            && statement.entry(entry).name.is_none()
        {
            return crate::decide::decided(check, node, statement.entry(entry).value);
        }
    }
    let operation = match (callee, postfixes.peek()) {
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
            .run()
            .scoped
            .self_closed()
            .cloned()
            .zip(check.run().scoped.self_type()),
        Expression::SelfValue => check
            .run()
            .scoped
            .self_value_closed()
            .cloned()
            .zip(check.run().scoped.self_value()),
        Expression::Name(name)
            if check.run().scoped.self_value_closed().is_some()
                && check
                    .run()
                    .scoped
                    .self_label()
                    .is_some_and(|(label, _)| label == statement.token_text(name))
                && check.run().find(statement.token_text(name)).is_none() =>
        {
            Some(self_with_closed(check)?).map(|(member, closed)| (closed, member))
        }
        Expression::Name(name) => crate::local::label(check, statement.token_text(name))
            .and_then(|label| label.closed.zip(Some(label.former))),
        _ => None,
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
            let written = statement.token_text(name);
            crate::local::find(check, written).map(|_| (name, written))
        }
        _ => None,
    };
    // A constant that a step or `.pointer` follows is the root of a place
    // in read-only static data (`language/values.md`, The address of a
    // constant).
    let constant = match statement.expression(primary) {
        Expression::Name(name)
            if reached.is_none()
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
            let written = statement.token_text(name);
            match crate::loops::local_of(check, written) {
                Some((Value::Local(local), _)) if check.is_constant(local) => {
                    Some(check.variable(Fresh::NEW, local)?)
                }
                Some(_) => None,
                None => match crate::resolve::member_named(check.run_mut(), written) {
                    Some((block, member)) if local.is_none() => {
                        Some(crate::resolve::member(check, block, member)?)
                    }
                    _ => None,
                },
            }
        }
        _ => None,
    };
    // A local of the scope that a step or `.pointer` follows is the root
    // of a place (`places.rs`).
    let head = match statement.expression(primary) {
        Expression::Name(name)
            if local.is_none()
                && reached.is_none()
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
            match crate::loops::local_of(check, statement.token_text(name)) {
                Some((Value::Local(local), _)) => Some(local),
                _ => None,
            }
        }
        _ => None,
    };
    let root = match (head, operation, reached, local) {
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
        (None, None, Some((block, member)), _) => {
            Root::Value(crate::resolve::member(check, block, member)?)
        }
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
            // A field of what stands for a type names a constructor of it.
            let mut subject = subject;
            let constant = match root {
                Root::Constant { name, .. } => Some(name),
                _ => None,
            };
            if let (PlaceStep::Field(name), true) = (step, steps.is_empty())
                && let Root::Value(typed) | Root::Constant { value: typed, .. } = root
            {
                let (typed, in_front) =
                    crate::front::named_in_front(check, node, &subject.began(), typed)?;
                // A part bound in front is read by its name, in a subject
                // of its own (`places.rs`, `taken`).
                if in_front {
                    subject = check.subject();
                }
                if stands_for_a_type(check, &typed)? {
                    let entries = postfixes.next_if(|next| matches!(next, Postfix::Call(_)));
                    if entries.is_some() {
                        subjects.pop();
                    }
                    let entries = entries.and_then(|entries| match entries {
                        Postfix::Call(entries) => Some(entries),
                        _ => None,
                    });
                    let type_ = former_applied(check, primary, typed)?;
                    root = Root::Value(construct(
                        check,
                        node,
                        type_,
                        Which::Name(Some(name)),
                        entries,
                    )?);
                    continue;
                }
                root = match constant {
                    Some(name) => Root::Constant { value: typed, name },
                    None => Root::Value(typed),
                };
            }
            steps.push((step, subject));
            continue;
        }
        let place = Place {
            root,
            steps: std::mem::take(&mut steps),
        };
        let typed = match postfix {
            Postfix::Pointer => crate::places::address(check, node, place)?,
            Postfix::Call(entries) => {
                let typed = crate::places::read(check, node, place)?;
                let typed = named(check, node, &subject.began(), typed)?;
                call(check, node, typed, subject, entries)?
            }
            Postfix::UnnamedConstructor(entries) => {
                let typed = crate::places::read(check, node, place)?;
                let typed = named(check, node, &subject.began(), typed)?;
                let type_ = former_applied(check, primary, typed)?;
                construct(check, node, type_, Which::Name(None), Some(entries))?
            }
            // `break` is the one field of the name of a loop, which a
            // jump reads (`loops.rs`, `jump`); no other value has it.
            Postfix::Break => {
                return Err(check.run_mut().error(
                    Code::NoSuchField,
                    at_node(node),
                    Message::new(
                        "only the name of a loop has the field `break`, called: `name.break(value)`",
                    ),
                ));
            }
            _ => {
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
    crate::places::read(check, node, Place { root, steps })
}

/// A term whose type the kernel finds. A part the kernel only checks
/// against a type (`Check::inferable`) that stands as the value a field
/// is read of, a pattern opens or a `match` looks at is bound by a
/// sequence with its type, which gives its name. `began` is where its
/// walk began.
pub(crate) fn with_its_type(
    check: &mut Ck<'_>,
    typed: Typed<Unknown>,
    began: &luminus_kernel::Began,
) -> Elab<Typed<Unknown>> {
    if check.inferable(&typed) {
        return Ok(typed);
    }
    // A part walked apart stays apart: the block of its name stands
    // where a rule takes it, as the part would have.
    match typed.walked() {
        Ok(walked) => {
            let began = *began;
            let block =
                check.walked_apart(move |check| bound_with_type(check, walked.part(), &began))?;
            Ok(block.part())
        }
        Err(typed) => bound_with_type(check, typed, began),
    }
}

/// A part bound to a name, as the block `{ name = part; name }`, which
/// states the type of the part.
fn bound_with_type(
    check: &mut Ck<'_>,
    typed: Typed<Unknown>,
    began: &luminus_kernel::Began,
) -> Elab<Typed<Unknown>> {
    let depth = check.run().scope.len();
    let mut writing = Writing::new(check, 1, None);
    let binding = check.bind_in_front(
        &mut writing.sequence,
        (typed, began),
        luminus_kernel::Verdict::Term,
        &[],
        None,
        false,
    )?;
    writing.entered(check, None, binding);
    let Value::Local(local) = binding else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let name = check.variable(Fresh::NEW, local)?;
    writing.finish(check, depth, name)
}

/// Whether what stands before a dot is a type, so that the dot names a
/// constructor of it: its type is a sort, or it is the former of a `type`.
/// Anything else is a value, and the dot reads a field of it.
fn stands_for_a_type(check: &mut Ck<'_>, typed: &Typed<Unknown>) -> Elab<bool> {
    let weak_type = check.weak_head(typed.type_())?;
    if let (Shape::Sort(..), _) = check.shape(weak_type)? {
        return Ok(true);
    }
    let value = check.value(typed)?;
    let weak = check.weak_head(value)?;
    Ok(match check.shape(weak)? {
        (Shape::Rigid(mentioned, _), _) => matches!(
            match mentioned.block {
                Some(block) => block.declaration(mentioned.member),
                None => check.run().writer.declaration(mentioned.member),
            },
            Some(luminus_terms::Declaration::Former { .. })
        ),
        _ => false,
    })
}

/// The fields of a record type, and what each writes beside its type;
/// none where the type is no record.
pub(crate) fn field_signs(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Elab<Option<(luminus_kernel::Fields, Vec<Sign>)>> {
    let fields = check.fields(type_)?;
    signs_of(check, type_, fields)
}

/// The fields of a value of a type with their names, read off its
/// constructor (`Check::fields_by_constructor`): those of a record, of
/// the constructor a branch knows the value is, or of the one the
/// indices of its type leave. With no value, the type alone tells.
pub(crate) fn constructor_field_signs(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    value: Option<Value<Unknown>>,
) -> Elab<Option<(luminus_kernel::Fields, Vec<Sign>)>> {
    let fields = check.fields_by_constructor(type_, value)?;
    signs_of(check, type_, fields)
}

fn signs_of(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    fields: Option<luminus_kernel::Fields>,
) -> Elab<Option<(luminus_kernel::Fields, Vec<Sign>)>> {
    let Some(fields) = fields else {
        let weak = check.weak_head(type_)?;
        if let (Shape::Unknown { unknown, .. }, _) = check.shape(weak)? {
            return Err(Stop::Refusal(Refusal::Stuck(unknown)));
        }
        return Ok(None);
    };
    let signs = match &fields.telescope {
        Some(telescope) => {
            let all = check.signature(telescope)?;
            all[telescope.given() as usize..].to_vec()
        }
        None => Vec::new(),
    };
    Ok(Some((fields, signs)))
}

/// What a constructor or a tuple of a type is, for the reading of its
/// entries: erased where the type is of class `ghost` at its declaration.
pub(crate) fn builds(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Callee> {
    Ok(match check.declared_erased(type_) {
        Ok(true) => Callee::Erased,
        // A class that waits on an unknown counts as one used once.
        Ok(false) | Err(Refusal::Stuck(_)) => Callee::Counted,
        Err(Refusal::Wrong(wrong)) => return Err(wrong.into()),
    })
}

/// The rule of a projection, for the field of a name. Where the type of
/// the value waits on an unknown, so does the reading. A path goes
/// through each some-type to its value, in a loop: O(the some-types).
pub(crate) fn project<'s>(
    check: &mut Ck<'s>,
    mut value: Typed<Unknown>,
    mut subject: Subject,
    name: Token,
) -> Elab<Typed<Unknown>> {
    let written = check.run().statement.token_text(name);
    loop {
        if let Some(on) = check.waits_on(value.type_())? {
            let type_ = None;
            let step = Step::Project {
                value,
                subject,
                name,
            };
            return postpone(check, step, type_, on, at_token(name));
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
            if let Some(count) = crate::some::fields(check, value.type_())? {
                let whole = with_its_type(check, value, &subject.began())?;
                value = check.projection(Fresh::NEW, whole, &subject, count as u32 - 1)?;
                subject = check.subject();
                continue;
            }
            return Err(check.run_mut().error(
                Code::NoSuchField,
                at_token(name),
                Message::new("this value has no field `{name}`").with("name", text(written)),
            ));
        };
        let whole = with_its_type(check, value, &subject.began())?;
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
fn taken_out(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    field_type: Value<Unknown>,
    name: Token,
) -> Elab<()> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(mentioned, _), _) = check.shape(weak)? else {
        return Ok(());
    };
    let run = check.run();
    let hidden = run
        .constructors(mentioned.block, mentioned.member)
        .is_some_and(|constructors| constructors.iter().any(|constructor| !constructor.public));
    let Some(module) = run.home(mentioned.block).filter(|_| hidden) else {
        return Ok(());
    };
    match check.class_of(field_type) {
        Ok(class) if class.used_once != luminus_kernel::Answer::No => {}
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
        _ => Message::new(
            "this field is used once, and `{module}` does not export the constructor that \
             holds it: call a function of the module",
        ),
    };
    Err(check.run_mut().error(
        Code::TokensOpenedOutsideModule,
        at_token(name),
        message.with("module", text(module.name())),
    ))
}

/// The rule of a call, over the entries of the source. Where the type of
/// the function waits on an unknown, so does the call.
pub(crate) fn call<'s>(
    check: &mut Ck<'s>,
    node: Node,
    function: Typed<Unknown>,
    subject: Subject,
    entries: Children<'s>,
) -> Elab<Typed<Unknown>> {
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
    let left_out = left_out_of(check, &filled);
    let mut met = met_in_one_binder(check, node, function_type, &filled, &left_out)?;
    crate::tokens::calling(check, &telescope, &left_out, |check| {
        check.call(Fresh::NEW, function, &subject, count, |check, parameter| {
            let position = parameter.position;
            match met.remove(&position) {
                Some(Met::Binder(type_)) => {
                    let type_ = check.written_back(type_, parameter.expected)?;
                    return Ok(Argument::Given(type_));
                }
                Some(Met::Entry(entry, part)) => {
                    let part = checked(check, entry, part.part(), parameter.expected)?;
                    return Ok(Argument::Given(part));
                }
                None => {}
            }
            // The fuel of a loop that reads a binder given last is given
            // last too. The ask where the other arguments ended is no
            // binder's (`Parameter::before`).
            if filled[position].is_none()
                && !parameter.before
                && (parameter.last || !crate::tokens::goes_last(check, position))
                && let Some(fuel) =
                    crate::measure::at_call(check, called, &parameter, at_node(node))
            {
                return fuel.map(Argument::from);
            }
            argument(check, node, filled[position], parameter, &signs[position])
        })
    })
}

/// What a call gives where its entries meet in one binder.
enum Met {
    /// The binder the call leaves out, given the type they meet in.
    Binder(Value<Unknown>),
    /// An entry walked apart, checked at the type of its binder: read in
    /// the system met, or as it was walked.
    Entry(Node, luminus_kernel::Walked<Unknown>),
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
    check: &mut Ck<'_>,
    call: Node,
    function_type: Value<Unknown>,
    filled: &[Option<Node>],
    left_out: &[bool],
) -> Elab<luminus_structures::Map<usize, Met>> {
    let mut met = luminus_structures::Map::default();
    if !matches!(check.standing(), Standing::Erased) {
        return Ok(met);
    }
    let mut telescope = check.telescope(function_type)?;
    if telescope.given() != 0 {
        return Ok(met);
    }
    // Each binder left out, with the entries whose type is it.
    let mut binders: Vec<(usize, Value<Unknown>, Vec<usize>)> = Vec::new();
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
            let part = check.walked_apart(|check| infer(check, entry))?;
            let type_ = part.type_();
            walked.push((position, entry, part));
            if check.waits_on(type_)?.is_some() {
                numbers = false;
                break;
            }
            match check.numeric(type_)? {
                kind @ (luminus_kernel::Numeric::Natural
                | luminus_kernel::Numeric::Integer
                | luminus_kernel::Numeric::Fixed { .. }) => {
                    kinds.push(kind);
                }
                _ => {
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
                    luminus_kernel::Numeric::Natural | luminus_kernel::Numeric::Integer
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
            crate::operators::Domain::Integer => Role::Integer,
            _ => Role::Natural,
        };
        let system = crate::literals::library(check, call, system, form)?;
        let of = check.as_expected(&system)?;
        let system = check.value(&system)?;
        met.insert(binder, Met::Binder(system));
        // Each entry read in the system they meet in, a word by its view.
        for (position, entry, part) in walked {
            let operand = Operand::Walked { node: entry, part };
            let Operand::Walked { part, .. } =
                crate::operators::met(check, entry, form, operand, meet, of)?
            else {
                return Err(Stop::from(luminus_kernel::Wrong::Malformed));
            };
            met.insert(position, Met::Entry(entry, part));
        }
    }
    Ok(met)
}

/// Which binders the entries of a call leave out: those with no entry
/// and those given `_`.
pub(crate) fn left_out_of(check: &Ck<'_>, filled: &[Option<Node>]) -> Vec<bool> {
    let statement = check.run().statement;
    filled
        .iter()
        .map(|entry| {
            entry.is_none_or(|entry| matches!(statement.expression(entry), Expression::Hole))
        })
        .collect()
}

/// An operand of a call the checker writes for a form of the language,
/// as an operator or a literal (`operators.rs`, `literals.rs`).
pub(crate) enum Operand {
    /// A part of the source, walked against the type of its binder.
    Node(Node),
    /// A part walked apart, to find its type or as a term the checker
    /// wrote for it, with the node it is blamed at: its events stand
    /// where the call takes it.
    Walked {
        node: Node,
        part: luminus_kernel::Walked<Unknown>,
    },
    /// No part: the binder is left out, as a call that does not give it
    /// leaves it, at the node it is blamed at.
    LeftOut(Node),
}

impl Operand {
    /// The node of the source it stands for.
    pub(crate) fn node(&self) -> Node {
        match self {
            Self::Node(node) | Self::Walked { node, .. } | Self::LeftOut(node) => *node,
        }
    }
}

/// Walks a part apart, to find its type before the call it is an
/// operand of is known.
pub(crate) fn walked(check: &mut Ck<'_>, node: Node) -> Elab<Operand> {
    let part = check.walked_apart(|check| infer(check, node))?;
    Ok(Operand::Walked { node, part })
}

/// The rule of a call of a function of the library, over operands the
/// checker gives: each fills the binder of its name where it has one
/// and the function a binder so named, the name of a role's binder being
/// the one its expected text writes, and the next binder that writes no
/// default otherwise. A binder none fills is left out, as in a call
/// of the source.
pub(crate) fn call_written(
    check: &mut Ck<'_>,
    node: Node,
    function: Typed<Unknown>,
    operands: Vec<(Option<&str>, Operand)>,
) -> Elab<Typed<Unknown>> {
    let telescope = check.telescope(function.type_())?;
    let signs = check.signature(&telescope)?;
    // A role's binders are named as its text names them, which the
    // declaration fits by place (`roles.rs`, `fits_expected`); any other
    // function's as it declares them.
    let callee = check.value(&function)?;
    let texts = match check.member_alone(callee)? {
        Some(mentioned) => check
            .run()
            .played_by(mentioned.block, mentioned.member)
            .and_then(crate::roles::binder_names)
            .filter(|names| names.len() == signs.len()),
        None => None,
    };
    let mut filled: Vec<Option<Operand>> = (0..signs.len()).map(|_| None).collect();
    let mut by_position = Vec::new();
    for (name, operand) in operands {
        let named = name.and_then(|name| match &texts {
            Some(texts) => texts.iter().position(|text| *text == Some(name)),
            None => signs
                .iter()
                .position(|sign| sign.name.as_deref() == Some(name)),
        });
        match named.filter(|position| filled[*position].is_none()) {
            Some(position) => filled[position] = Some(operand),
            None => by_position.push(operand),
        }
    }
    let mut by_position = by_position.into_iter();
    for (slot, sign) in filled.iter_mut().zip(&signs) {
        if slot.is_none() && sign.asked == Asked::Written {
            *slot = by_position.next();
        }
    }
    if by_position.next().is_some() {
        return Err(Stop::from(luminus_kernel::Wrong::ArgumentCount));
    }
    stand_at(check, at_node(node));
    let subject = check.subject();
    fill_and_call(check, node, function, subject, signs, filled)
}

/// Whether a type is a sort, or may become one: one that waits on an
/// unknown or on a variable.
fn may_be_sort(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    Ok(matches!(
        check.shape(weak)?.0,
        Shape::Sort(..) | Shape::Unknown { .. } | Shape::Neutral(_)
    ))
}

/// What a function is as a callee, by the kind of its type: erased, or
/// counted where it runs, is tracked or is run by the checker.
fn kind_of_callee(check: &mut Ck<'_>, telescope: &luminus_kernel::Telescope) -> Elab<Callee> {
    Ok(match check.telescope_kind(telescope)? {
        Kind::Erased => Callee::Erased,
        Kind::Runs | Kind::Tracked | Kind::Checked => Callee::Counted,
    })
}

/// What a function of a type is as a callee.
pub(crate) fn callee_of(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Callee> {
    let telescope = check.telescope(type_)?;
    kind_of_callee(check, &telescope)
}

/// The rule of a call over operands the checker gives, of a function
/// walked since `subject` was asked: they fill its first binders, in
/// order, and the entries the source writes after them, where there are,
/// are read against the binders left as any list is (`call.rs`).
pub(crate) fn call_with<'s>(
    check: &mut Ck<'s>,
    node: Node,
    function: Typed<Unknown>,
    subject: Subject,
    given: Vec<Operand>,
    written: Option<(Children<'s>, Callee)>,
) -> Elab<Typed<Unknown>> {
    let telescope = check.telescope(function.type_())?;
    let signs = check.signature(&telescope)?;
    let count = given.len();
    if count > signs.len() {
        return Err(Stop::from(luminus_kernel::Wrong::ArgumentCount));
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
    fill_and_call(check, node, function, subject, signs, filled)
}

/// The rule of a call whose entries are filled: each binder its operand,
/// or what a call that leaves it out gets.
fn fill_and_call(
    check: &mut Ck<'_>,
    node: Node,
    function: Typed<Unknown>,
    subject: Subject,
    signs: Vec<luminus_kernel::Sign>,
    mut filled: Vec<Option<Operand>>,
) -> Elab<Typed<Unknown>> {
    let count = signs.len();
    let callee = check.value(&function)?;
    let telescope = check.telescope(function.type_())?;
    let left_out: Vec<bool> = filled
        .iter()
        .map(|operand| matches!(operand, None | Some(Operand::LeftOut(_))))
        .collect();
    crate::tokens::calling(check, &telescope, &left_out, |check| {
        check.call(Fresh::NEW, function, &subject, count, |check, parameter| {
            let position = parameter.position;
            // The fuel of a loop that reads a binder given last is given
            // last too. The ask where the other arguments ended is no
            // binder's (`Parameter::before`).
            if filled[position].is_none()
                && !parameter.before
                && (parameter.last || !crate::tokens::goes_last(check, position))
                && let Some(fuel) =
                    crate::measure::at_call(check, callee, &parameter, at_node(node))
            {
                return fuel.map(Argument::from);
            }
            match filled[position].take() {
                Some(Operand::Node(entry)) => {
                    argument(check, node, Some(entry), parameter, &signs[position])
                }
                Some(Operand::Walked { node: at, part }) => {
                    stand_at(check, at_node(at));
                    checked(check, at, part.part(), parameter.expected).map(Argument::from)
                }
                None | Some(Operand::LeftOut(_)) => {
                    argument(check, node, None, parameter, &signs[position])
                }
            }
        })
    })
}

/// The field of that number of a value the checker wrote, with its
/// type.
pub(crate) fn field_written(
    check: &mut Ck<'_>,
    typed: Typed<Unknown>,
    field: u32,
) -> Elab<Typed<Unknown>> {
    let subject = check.subject();
    Ok(check.projection(Fresh::NEW, typed, &subject, field)?)
}

/// The role `Equal` at a type and two sides; LUS1004 where the run does
/// not play it with `Unit` and `Empty`.
pub(crate) fn equal_of_role(
    check: &mut Ck<'_>,
    at: At,
    sides: [Value<Unknown>; 3],
) -> Elab<Value<Unknown>> {
    let equal = match role_mention(check, Role::Equal)? {
        Some(former) => {
            let former = check.value(&former)?;
            Some(
                check
                    .applied(luminus_kernel::Callee::Value(former), &sides)?
                    .0,
            )
        }
        None => None,
    };
    equal.ok_or_else(|| {
        check.run_mut().error(
            Code::UnknownName,
            at,
            Message::new(
                "the checker states an `Equal` here, which reads the roles `Equal`, `Unit` and `Empty`, and this run does not play them all",
            ),
        )
    })
}

/// The rule of a `match` over the branches of the source. The motive is
/// the type expected, whatever the scrutinee.
fn match_<'s>(
    check: &mut Ck<'s>,
    node: Node,
    scrutinee: Node,
    branches: Children<'s>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    // A scrutinee that is fields of records from a variable is the
    // nested pattern on the variable: each record on the way is opened in
    // front, and the `match` is on the name of the field.
    let path = refined_path(check, scrutinee)?;
    // The rows decide where the scrutinee stands: a split looks at it, a
    // name binds it, and the default branch is given it back. So it is
    // walked apart, and its uses count where the rows take it.
    let began = check.began();
    let walked = check.walked_apart(|check| match path {
        Some(field) => Ok::<_, Stop>(check.variable(Fresh::NEW, field)?),
        None => infer(check, scrutinee),
    })?;
    // A scrutinee that gives a new value is bound first.
    let typed = named(check, scrutinee, &began, walked.part())?;
    let typed = with_its_type(check, typed, &began)?;
    let value = check.value(&typed)?;
    match_on(check, node, scrutinee, branches, (typed, value), expected)
}

/// A scrutinee written as fields of records from a local with no value,
/// opened in front of the statement in work a record at a time (`syntax.md`,
/// Refinement): the opening defines each record as its constructor over
/// the names of its fields (`Check::open_statement`), so what the `match`
/// learns of the last is learned of the path. The local of the last
/// field; none for any other scrutinee, or where no statement stands
/// in front.
fn refined_path<'s>(
    check: &mut Ck<'s>,
    scrutinee: Node,
) -> Elab<Option<luminus_kernel::Local<Unknown>>> {
    let statement = check.run().statement;
    let Expression::Operand { primary, postfixes } = statement.expression(scrutinee) else {
        return Ok(None);
    };
    let Expression::Name(head) = statement.expression(primary) else {
        return Ok(None);
    };
    let mut steps = Vec::new();
    for postfix in postfixes.map(|postfix| statement.postfix(postfix)) {
        match postfix {
            Postfix::Field(name) => steps.push(statement.token_text(name)),
            _ => return Ok(None),
        }
    }
    if steps.is_empty() || !check.run().context.any::<crate::front::Front>() {
        return Ok(None);
    }
    let Some((Value::Local(mut at), _)) = crate::loops::local_of(check, statement.token_text(head))
    else {
        return Ok(None);
    };
    if check.local_value(at).is_some() || crate::cells::cell_of(check, at).is_some() {
        return Ok(None);
    }
    for step in steps {
        let type_ = check.local_type(at);
        let Ok(Some((fields, signs))) = field_signs(check, type_) else {
            return Ok(None);
        };
        let Some(index) = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(step))
        else {
            return Ok(None);
        };
        let Some(mut writing) = front::take(check) else {
            return Ok(None);
        };
        writing.reserve(check, fields.count);
        let mut bindings = Vec::with_capacity(fields.count);
        let opened = check.in_front(writing.statement, (), |check, ()| {
            let subject = check.subject();
            let whole = check.variable(Fresh::NEW, at)?;
            Ok::<_, Stop>(check.open_statement(
                &mut writing.sequence,
                whole,
                &subject,
                fields.count,
                |_, _, binding| {
                    bindings.push(binding);
                    None
                },
            )?)
        });
        for binding in &bindings {
            writing.entered(check, None, *binding);
        }
        front::put(check, writing);
        opened?;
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
    check: &mut Ck<'s>,
    node: Node,
    scrutinee: Node,
    branches: Children<'s>,
    (typed, scrutinee_value): (Typed<Unknown>, Value<Unknown>),
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let scrutinee_type = typed.type_();
    // The rows read the type of the scrutinee, and ask each constructor
    // whether it fits the value (`Check::probe`), which reads its head.
    let waits = match check.waits_on(scrutinee_type)? {
        Some(on) => Some(on),
        None => check.waits_on(scrutinee_value)?,
    };
    if let Some(on) = waits {
        // Its ends are walked when the walk is taken up, after its
        // statement may have gone on.
        let ends = crate::loops::ends_at(check, node);
        crate::meetings::decided_before(check, node, ends)?;
        let step = Step::Match {
            node,
            scrutinee,
            branches,
            value: (typed, scrutinee_value),
            expected,
        };
        return postpone(check, step, Some(expected), on, at_node(node));
    }
    let statement = check.run().statement;
    let rows: Vec<(Node, Node)> = branches
        .filter_map(|branch| statement.branch(branch))
        .map(|branch| (branch.pattern, branch.body))
        .collect();
    // A rule that reads the motive before its branches reads it decided.
    if check.reads_motive(scrutinee_type)? {
        let ends = crate::loops::ends_at(check, node);
        crate::meetings::decided_before(check, node, ends)?;
    }
    let sides = (scrutinee_type, scrutinee_value);
    if let Some(cast) = transport(check, node, &rows, sides, expected)? {
        // The cast holds the proof as its value written back, where
        // nothing is counted: the walk of the scrutinee stands nowhere.
        check.given_up(typed);
        return Ok(cast);
    }
    let value = (typed, scrutinee_value);
    crate::rows::match_rows(check, node, scrutinee, &rows, value, expected)
}
