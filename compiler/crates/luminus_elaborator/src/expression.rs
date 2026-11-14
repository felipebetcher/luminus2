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
//! The binders of a function type are those the source writes and, before
//! each, one with no name for every `_` in the place of an argument of
//! its type. A function with no `->` gives the tuple of no field, and so
//! does a block with no value.
//!
//! A block is a loop over its statements, each by the rule of a statement
//! of a sequence, and is written as one sequence. A pattern that takes a
//! tuple or a record apart is one statement that opens the value, and a
//! pattern inside it one more statement on that field, so patterns are
//! flat in the sequence whatever their nesting. A `match` on a record is
//! written the same way, since a record is taken apart by its fields
//! alone.
//!
//! The names of a block fill the frames of the kernel's sequence in
//! chunks, since how many names a pattern binds is known only once the
//! type of its value is: each chunk is twice the one before, so a name is
//! found through O(log statements) frames while the block is elaborated,
//! and the sequence written is one, whose names the kernel holds in one
//! frame.
//!
//! A part that a rule looks at or gives to a binder, and that gives a new
//! value, is bound in front of the statement in work (`front.rs`): the
//! sequence of a block is held by the front while a statement's value is
//! walked, and taken to add the statement once it is. A term written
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
//! `p.dereference` is read as `read(at = p)` or `move_out(at = p)` by the
//! class of what `p` points to, bound in front and opened, its equation
//! `same` taken apart so that the value read is the content
//! (`dereferenced`, `front::taken_apart`), and `p.dereference.pointer` is
//! `p`. `loops.rs` reads `mutable p.dereference = e;` as the statement
//! `write(at = p, value = e)`. Each leaves the access out for the search.
//!
//! A `T` where a `Content(T)` is expected is its `.Initialized`: a
//! constructor or a literal is walked at `T` and a name or a call whose
//! type is `T` is wrapped (`initialized`).
//!
//! A value of a type that stands where another is expected, the two one
//! former at arguments a proof in scope shows equal, is cast along each
//! proof, left to right (`cast_where_equal`). Where no proof in scope
//! shows two values equal, the hole of their `Equal` is decided there,
//! quietly, by the arithmetic or decided equality: a goal that does not
//! hold is no cast and no error (`decided_equation`). A tuple with no type
//! to take, where several fields hold one local that a later type names,
//! states after the last of them that each other one equals the first
//! (`tuple_of_its_fields`).
//!
//! A `match` on a proof of `Equal` whose type expected is no proposition,
//! whose branch refines a variable that nothing else in scope names, is
//! written as a `cast` along an `ap` (`transport`), its branch walked with
//! the name of the variable bound to the other side.
//!
//! A constructor is written through `Elaboration::may_write` where a value
//! is built with or without its type before the dot (`constructing`). A
//! field path reads through any constructor a field that is copied, and is
//! LUS4022 for one used once (`taken_out`).
//!
//! **Not built yet.** `not_built` is the one error of a form the compiler
//! does not build: LUS9004, with the section of its rule. The
//! forms it is raised for here are `constant` in a part whose type was
//! found late, a step after the address of a constant, a field of a cell,
//! the address of a field of a local, an index after a field or a call,
//! and the forms after these that no rule takes. A part whose walk waited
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
    Argument, Asked, BinderPart, Binds, DefaultPart, Expected, Fresh, Refusal, Sequence, Shape,
    Sign, Standing, Subject, Typed, Value,
};
use luminus_syntax::{
    BinderForm, Children, Expression, Node, Pattern, Postfix, StatementForm, Token,
};
use luminus_terms::{Class, Kind, Kinded, Member, Read, Target, Unknown};

use crate::call::{Callee, Entries, argument, hole, read_entries};
use crate::elaboration::{Ck, Elab, Stop, blame, node as at_node, token as at_token};
use crate::front::{self, Front, named};
use crate::library::Name;
use crate::marks::{Marking, marking};
use crate::names::At;
use crate::names::{Constructor, Stands};
use crate::paths::{Leaves, leave};
use crate::resolve::{Resolved, bare, close_in_scope, resolve, untyped};
use crate::unify::{Since, fits, settle_statement};
use crate::unknowns::Role;
use crate::walk::{Step, postpone};
use luminus_kernel::{Escape, QuoteTarget, quote_naming};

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

fn escaped(escape: Escape) -> Stop {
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
    role: Role,
) -> Elab<(Unknown, Typed<Unknown>)> {
    let (unknown, typed) = check.hole(expected)?;
    let run = check.run_mut();
    let place = run.place(at);
    let entry = run.unknowns.entry_mut(unknown);
    (entry.role, entry.place) = (role, place);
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
fn written_type(check: &mut Ck<'_>, node: Node) -> Elab<Typed<Unknown>> {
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
    let statement = check.run().statement;
    match statement.expression(node) {
        Expression::Operand { primary, postfixes } => operand(
            check,
            node,
            primary,
            postfixes,
            crate::operators::Read::Value,
        ),
        Expression::Name(name) => mention(check, node, name),
        Expression::Sort => sort(check, None),
        Expression::Marked { .. } if matches!(marking(statement, node), Marking::Sort(..)) => {
            let Marking::Sort(class, _) = marking(statement, node) else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            sort(check, class)
        }
        Expression::TupleType { binders } => {
            let binders: Vec<Node> = binders.collect();
            tuple_type(check, &binders)
        }
        Expression::SelfType if check.run().of_statement.self_closed.is_some() => {
            let subject = check.subject();
            crate::local::self_called(check, node, None, subject)
        }
        Expression::SelfType if check.run().of_statement.self_type.is_some() => {
            let former = check
                .run()
                .of_statement
                .self_type
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            own(check, former)
        }
        Expression::SelfValue if crate::loops::self_join(check).is_some() => {
            let join = crate::loops::self_join(check).ok_or(luminus_kernel::Wrong::Malformed)?;
            Ok(check.variable(Fresh::NEW, join)?)
        }
        Expression::SelfValue if check.run().of_statement.self_value.is_some() => {
            let member = check
                .run()
                .of_statement
                .self_value
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            crate::root_module::named_inside(check, member, at_node(node));
            own(check, member)
        }
        _ => infer_other(check, node),
    }
}

/// The other forms of `infer_form`, apart so that the frame of that walk
/// holds none of them.
#[inline(never)]
fn infer_other<'s>(check: &mut Ck<'s>, node: Node) -> Elab<Typed<Unknown>> {
    let statement = check.run().statement;
    match statement.expression(node) {
        Expression::Marked { .. } => match marking(statement, node) {
            Marking::Kind(kind, function_node) => {
                function(check, function_node, Some(kind), Before::Nothing).map(|written| written.typed)
            }
            Marking::Constant(operand) => computed(check, node, operand, None),
            // A `type` that nothing binds, marked with its class.
            Marking::Type(class, operand) => crate::local::unbound_type(check, Some(class), operand),
            Marking::Holding { .. } => Err(check.run_mut().error(
                Code::MarkDoesNotFit,
                at_node(node),
                Message::new(
                    "a mark that changes a class stands at the head of the type of a binder or of a field of a result tuple",
                ),
            )),
            Marking::Plain | Marking::Sort(..) => Err(luminus_kernel::Wrong::Malformed.into()),
        },
        Expression::Hole => hole(check, node, None),
        Expression::Type { .. } => crate::local::unbound_type(check, None, node),
        // `Self` names a `type` and `self` a function only in its body.
        Expression::SelfType => Err(check.run_mut().error(
            Code::UnknownName,
            at_node(node),
            Message::new("no `Self` is in scope here: it names a `type` in its body"),
        )),
        Expression::SelfValue => Err(check.run_mut().error(
            Code::UnknownName,
            at_node(node),
            Message::new("no `self` is in scope here: it names a function in its body"),
        )),
        Expression::Function { .. } => {
            function(check, node, None, Before::Nothing).map(|written| written.typed)
        }
        Expression::Match {
            scrutinee,
            branches,
        } => {
            let motive = unknown_expected(check, node)?;
            let writes =
                crate::loops::writing_part(check, node, (Some(motive), true), |check, asked| {
                    match_(check, node, scrutinee, branches, asked)
                })?;
            match writes {
                Some(typed) => Ok(typed),
                None => match_(check, node, scrutinee, branches, motive),
            }
        }
        Expression::Block { items, has_value } => {
            let writes = crate::loops::writing_part(check, node, (None, false), |check, asked| {
                block(check, node, items, has_value, Some(asked))
            })?;
            match writes {
                Some(typed) => Ok(typed),
                None => block(check, node, items, has_value, None),
            }
        }
        Expression::Tuple { entries } => tuple_of_its_fields(check, node, entries),
        Expression::Number(token) => crate::literals::number(check, node, token, None, false),
        Expression::Float(_) => crate::literals::float(check, node, None),
        Expression::String(token) => crate::literals::string(check, node, token),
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
        Expression::Lambda { .. } => Err(check.run_mut().error(
            Code::CannotInfer,
            at_node(node),
            Message::new("nothing gives the type of this function: write the types of its binders"),
        )),
        Expression::Loop {
            name,
            invariants,
            unbounded,
            body,
        } => crate::loops::loop_(check, node, (name, invariants, unbounded, body), None),
        Expression::Constructor { .. } | Expression::UnnamedConstructor { .. } => {
            Err(check.run_mut().error(
                Code::ConstructorWithoutType,
                at_node(node),
                Message::new(""),
            ))
        }
        _ => Err(not_built(check, node, "this form", "syntax.md#grammar")),
    }
}

fn check_form<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let statement = check.run().statement;
    // A lambda, a constructor and a tuple read the type expected of them:
    // where it waits on an unknown, so does their walk.
    let takes_its_type = match statement.expression(node) {
        Expression::Lambda { .. }
        | Expression::Constructor { .. }
        | Expression::UnnamedConstructor { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. } => true,
        Expression::Operand { primary, .. } => matches!(
            statement.expression(primary),
            Expression::Constructor { .. }
        ),
        _ => false,
    };
    if takes_its_type && let Some(on) = check.waits_on(expected.type_())? {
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
    match statement.expression(node) {
        Expression::Lambda { parameters, body } if lifts(check) => {
            lifted_lambda(check, node, parameters, body, expected)
        }
        Expression::Function { body: Some(_), .. } if lifts(check) => {
            lifted_function(check, node, node, None, expected)
        }
        Expression::Marked { .. }
            if lifts(check)
                && matches!(
                    marking(statement, node),
                    Marking::Kind(_, function_node)
                        if matches!(statement.expression(function_node), Expression::Function { body: Some(_), .. })
                ) =>
        {
            let Marking::Kind(kind, function_node) = marking(statement, node) else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            lifted_function(check, node, function_node, Some(kind), expected)
        }
        Expression::Lambda { parameters, body } => lambda(check, node, parameters, body, expected),
        // A function with its binders written, its result too and no
        // kind written, is of the kind of the type expected, as a lambda
        // is (`language/theory.md`, Three kinds of function).
        Expression::Function {
            body: Some(_),
            result: Some(_),
            ..
        } => {
            let kind = expected_kind(check, expected)?;
            let written = function(check, node, kind, Before::Expected(expected.type_()))?;
            checked(check, node, written.typed, expected)
        }
        Expression::Constructor { name } => {
            construct(check, node, expected, Which::Name(Some(name)), None)
        }
        Expression::UnnamedConstructor { entries } => {
            construct(check, node, expected, Which::Name(None), Some(entries))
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
            let writes =
                crate::loops::writing_part(check, node, (Some(expected), true), |check, asked| {
                    match_(check, node, scrutinee, branches, asked)
                })?;
            match writes {
                Some(typed) => Ok(typed),
                None => match_(check, node, scrutinee, branches, expected),
            }
        }
        Expression::Hole => hole(check, node, Some(expected)),
        Expression::Block { items, has_value } => {
            let writes = crate::loops::writing_part(
                check,
                node,
                (Some(expected), false),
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
        Expression::Number(token) => {
            crate::literals::number(check, node, token, Some(expected), false)
        }
        Expression::Float(_) => crate::literals::float(check, node, Some(expected)),
        Expression::List { items } => match crate::arrays::list(check, node, items, expected)? {
            Some(array) => Ok(array),
            None => crate::literals::list(check, items, expected),
        },
        Expression::Array { item, count } => {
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
        _ => check_inferred(check, node, expected),
    }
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
        if let Some((name, domain)) = crate::operators::at_number(check, operation, first)? {
            let library = crate::operators::member_for(check, name, domain);
            callee = library.ok_or_else(|| {
                crate::literals::missing(check, node, name, "the function of an operation")
            })?;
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
    let trial = crate::elaboration::attempt(check);
    let fits = check.fits(declared, wanted);
    crate::elaboration::give_up(check, trial);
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
            front::body(check, result, |check| {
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
    fit_or_cast(check, node, typed, expected)
}

/// A part walked against the type expected: the two fit, or a list of
/// cells is seen as the array expected, or one former at arguments
/// proved equal is cast; any other pair is the mismatch.
pub(crate) fn fit_or_cast(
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
    let typed = match crate::arrays::cells_where_array(check, node, typed, wanted)? {
        Ok(sized) => return Ok(sized),
        Err(typed) => typed,
    };
    // Two types that differ: one former at arguments proved equal is a
    // cast, and any other pair the mismatch.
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
    Err(luminus_kernel::Wrong::Mismatch.into())
}

/// A part against the type expected: the rule that fits the two, and
/// where they differ, the comparison that says where.
pub(crate) fn checked(
    check: &mut Ck<'_>,
    node: Node,
    typed: Typed<Unknown>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let found = typed.type_();
    match check.checked(typed, expected)? {
        Ok(checked) => Ok(checked),
        Err(luminus_kernel::Mismatched(typed)) => {
            if let Ok(sized) =
                crate::arrays::cells_where_array(check, node, typed, expected.type_())?
            {
                return Ok(sized);
            }
            if let Some(message) = conversion_named(check, found, expected.type_()) {
                return Err(check.run_mut().error(
                    Code::TypeMismatch,
                    at_node(node),
                    Message::new(message),
                ));
            }
            fits(check, found, expected.type_(), at_node(node))?;
            Err(luminus_kernel::Wrong::Mismatch.into())
        }
    }
}

/// `p.dereference` where a value is expected (`language/memory.md`,
/// Paths): a read of the cell at `p`, `read(at = p)` at a type of class
/// `free` and `move_out(at = p)` at any other, bound in front of its
/// statement, which gives the value read. Its access is a token the call
/// leaves out, which the search finds. In an erased position no path
/// goes through an address (LUS2011): a content is named through its
/// access. On what is not a `Pointer` it is LUS2011.
fn dereferenced(check: &mut Ck<'_>, node: Node, primary: Node) -> Elab<Typed<Unknown>> {
    if matches!(check.standing(), Standing::Erased) {
        return Err(check.run_mut().error(
            Code::NoSuchField,
            at_node(node),
            Message::new(
                "where nothing runs no path goes through an address: name what the cell holds through its access",
            ),
        ));
    }
    let began = check.began();
    let at = walked(check, primary)?;
    read_at(check, node, &began, at)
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
        (Shape::Rigid(of, Some(arguments)), _) if arguments.count() == 1 => {
            match address(of.block) {
                Some(home) => check
                    .run_mut()
                    .library_member_in(Name::Pointer, home)
                    .filter(|(block, member)| {
                        *member == of.member
                            && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block))
                    })
                    .map(|_| (home, check.argument_at(arguments, 0))),
                None => None,
            }
        }
        _ => None,
    };
    let Some((home, held)) = pointer else {
        return Err(check.run_mut().error(
            Code::NoSuchField,
            at_node(node),
            Message::new(
                "`.dereference` names the cell an address points to, and this is no `Pointer`",
            ),
        ));
    };
    let free = matches!(check.class_of(held?)?, class if class.in_program == luminus_kernel::Answer::Yes && class.used_once == luminus_kernel::Answer::No);
    let name = if free { Name::Read } else { Name::MoveOut };
    let Some((block, member)) = check.run_mut().library_member_in(name, home) else {
        return Err(crate::literals::missing(
            check,
            node,
            name,
            "a read of a cell",
        ));
    };
    let function = crate::resolve::member(check, block, member)?;
    let read = call_written(check, node, function, vec![(Some("at"), at)])?;
    // What the read gives is opened into names with none written: the
    // access it gives back comes into scope, and the value is the first.
    let Some(names) = crate::front::opened(check, node, began, read, 3)? else {
        return Err(check.run_mut().error(
            Code::OperatorCannotBeUsed,
            at_node(node),
            Message::new(
                "a read of a cell takes its access, and no statement stands here to bind it in front: write it in the body of a function",
            ),
        ));
    };
    let (Some(&value), Some(&same)) = (names.first(), names.get(1)) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    // The equation of the read is taken apart: the value read is the
    // content, by conversion.
    crate::front::taken_apart(check, node, same)?;
    Ok(check.variable(Fresh::NEW, value)?)
}

/// A `T` where a `Content(T)` is expected is its `.Initialized`
/// (`language/memory.md`, A cell and its content): a value of `T`, and a
/// constructor of `T`, a literal or a call whose type only that place
/// fixes, each taken at `T`. None where no `Content` is expected, where
/// the part names a constructor of `Content`, and where it is a value of
/// the `Content` expected.
fn initialized(
    check: &mut Ck<'_>,
    node: Node,
    expected: Expected<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
    let weak = check.weak_head(expected.type_())?;
    let (Shape::Rigid(asked, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if arguments.count() != 1 {
        return Ok(None);
    }
    let now = check.run().statement_index;
    let Some((block, member)) = check.run_mut().library_member(Name::Content, Some(now)) else {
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
        // `.Uninitialized` and `.Initialized(v)` are of `Content`.
        Some(Some(name))
            if matches!(statement.token_text(name), "Uninitialized" | "Initialized") =>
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
    let self_value = check.run_mut().of_statement.self_value.take();
    let walked = walk(check);
    check.run_mut().of_statement.self_value = self_value;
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
/// so that a type written back from it stands at the level it has.
fn sort(check: &mut Ck<'_>, class: Option<Class>) -> Elab<Typed<Unknown>> {
    Ok(check.sort(Fresh::NEW, class)?)
}

/// A mention of a member of the block in work.
pub(crate) fn own(check: &mut Ck<'_>, member: Member) -> Elab<Typed<Unknown>> {
    Ok(check.mention(Fresh::NEW, Target::Own(member))?)
}

/// A name that stands alone: a binder in scope, a name of the block in
/// work, a name of the file that an earlier statement brought, or a
/// `public` name of the prelude (`resolve.rs`).
fn mention<'s>(check: &mut Ck<'s>, node: Node, name: Token) -> Elab<Typed<Unknown>> {
    let written = check.run().statement.token_text(name);
    if let Some(join) = crate::loops::label_join(check, written) {
        return Ok(check.variable(Fresh::NEW, join)?);
    }
    // The label of the function of the definition in work names the
    // definition, as `self` does there, where no binder hides it.
    if let Some((label, member)) = check.run().of_statement.self_label
        && label == written
        && check.run().find(written).is_none()
    {
        crate::root_module::named_inside(check, member, at_token(name));
        return own(check, member);
    }
    // The label of a `type` being written names it, as `Self` does.
    if let Some(label) = crate::local::label(check, written) {
        let subject = check.subject();
        let closed = label.closed.unwrap_or_default();
        return crate::local::former_at(check, node, (label.former, &closed), None, subject);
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
        Resolved::Own(None) => return Err(untyped(run, written)),
        Resolved::Stands(stands) => Some(stands),
        Resolved::Root | Resolved::Outside => bare(run, written),
    };
    match stands {
        Some(Stands::Member(block, member)) => crate::resolve::member(check, block, *member),
        Some(Stands::Failed) => Err(untyped(run, written)),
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

/// A name the rules know, as the checker mentions it for a term it
/// writes itself: the declaration of the file where the file is the
/// prelude, and the prelude's whatever the file binds the name to
/// otherwise. None where the run has no such name.
/// Whether a name the rules know is in scope where `known_name` would
/// mention it, writing nothing.
pub(crate) fn knows(check: &mut Ck<'_>, name: Name) -> bool {
    let run = check.run_mut();
    let now = run.statement_index;
    if run.names.header.knows
        && let Some(found) = run
            .own
            .get(name.spelling())
            .copied()
            .filter(|own| own.statement < now)
    {
        return found.member.is_some();
    }
    run.library_member(name, Some(now)).is_some()
}

pub(crate) fn known_name(check: &mut Ck<'_>, name: Name) -> Elab<Option<Typed<Unknown>>> {
    let run = check.run_mut();
    if run.names.header.knows {
        let now = run.statement_index;
        if let Some(found) = run
            .own
            .get(name.spelling())
            .copied()
            .filter(|own| own.statement < now)
        {
            return match found.member {
                Some(member) => own(check, member).map(Some),
                None => Ok(None),
            };
        }
    }
    let now = check.run().statement_index;
    match check.run_mut().library_member(name, Some(now)) {
        Some((block, member)) => crate::resolve::member(check, block, member).map(Some),
        None => Ok(None),
    }
}

/// A primary and what follows it: calls, and a constructor after the type
/// that gives it.
fn operand<'s>(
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
    // The name of a loop in work stands only as a jump, at an end of
    // the loop (`paths.rs`, `leave`).
    if let Expression::Name(head) = statement.expression(primary)
        && crate::loops::loop_named(check, statement.token_text(head)).is_some()
    {
        return Err(crate::loops::not_a_jump(check, node));
    }
    let mut postfixes: Vec<Postfix<'s>> = postfixes.map(|node| statement.postfix(node)).collect();
    // `p.dereference` names the cell `p` points to: read where a value
    // is expected, and `p` again where `.pointer` follows.
    if let Some(Postfix::Dereference) = postfixes.first() {
        postfixes.remove(0);
        let addressed = matches!(postfixes.first(), Some(Postfix::Pointer));
        if addressed {
            postfixes.remove(0);
        }
        let mut subjects: Vec<Subject> = postfixes.iter().map(|_| check.subject()).collect();
        let mut typed = if addressed {
            infer(check, primary)?
        } else {
            dereferenced(check, node, primary)?
        };
        for postfix in postfixes {
            let subject = subjects.pop().expect("one subject for each postfix");
            typed = named(check, node, &subject.began(), typed)?;
            typed = match postfix {
                Postfix::Call(entries) => call(check, node, typed, subject, entries)?,
                // `p.dereference.x` is `p.x`, a field of a cell.
                Postfix::Field(_) if !addressed => {
                    return Err(not_built(
                        check,
                        node,
                        "a field of a cell",
                        "memory.md#a-record-in-a-cell",
                    ));
                }
                Postfix::Field(name) => project(check, typed, subject, name)?,
                _ => {
                    return Err(not_built(
                        check,
                        node,
                        "this after a cell",
                        "memory.md#paths",
                    ));
                }
            };
        }
        return Ok(typed);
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
                Stands::Failed => {
                    let run = check.run_mut();
                    let written = run.statement.token_text(head);
                    return Err(untyped(run, written));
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
            .of_statement
            .self_closed
            .clone()
            .zip(check.run().of_statement.self_type),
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
            crate::local::former_at(check, node, (former, &closed), Some(entries), subject)?;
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
    // A local with an address that `.pointer` or an index follows is not
    // read: the step is through its address.
    let erased = matches!(check.standing(), Standing::Erased);
    let addressed_local = match statement.expression(primary) {
        Expression::Name(name)
            if matches!(postfixes.peek(), Some(Postfix::Pointer | Postfix::Index(_)))
                || ends_in_pointer(&postfixes)
                || (!erased && matches!(postfixes.peek(), Some(Postfix::Field(_)))) =>
        {
            let written = statement.token_text(name);
            match crate::loops::local_of(check, written) {
                Some((Value::Local(local), _)) if crate::cells::cell_of(check, local).is_some() => {
                    Some(local)
                }
                _ => None,
            }
        }
        _ => None,
    };
    // An index right after a name reaches an element through the address
    // the name holds, or is: the address is walked where the call that
    // reads the element takes it.
    let mut indexed = match statement.expression(primary) {
        Expression::Name(name) if matches!(postfixes.peek(), Some(Postfix::Index(_))) => {
            let written = statement.token_text(name);
            match crate::loops::local_of(check, written) {
                Some((Value::Local(local), _)) => Some(local),
                _ => None,
            }
        }
        _ => None,
    };
    // A field of a local whose fields were written reads the one written,
    // or the field of the local as it was (`records.rs`).
    if let Expression::Name(name) = statement.expression(primary)
        && let Some(Postfix::Field(field)) = postfixes.peek().copied()
        && let Some((Value::Local(local), _)) =
            crate::loops::local_of(check, statement.token_text(name))
        && crate::records::any_written(check, local)
        && let Some((number, _)) = field_number(check, local, field)?
    {
        postfixes.next();
        let subject = subjects.pop().expect("one subject for each postfix");
        let mut typed = match crate::records::field_read(check, local, number) {
            Some(held) => check.variable(Fresh::NEW, held)?,
            None => {
                let whole = check.variable(Fresh::NEW, local)?;
                check.projection(Fresh::NEW, whole, &subject, number)?
            }
        };
        for postfix in postfixes.by_ref() {
            let subject = subjects.pop().expect("one subject for each postfix");
            typed = named(check, node, &subject.began(), typed)?;
            match postfix {
                Postfix::Field(name) => typed = project(check, typed, subject, name)?,
                Postfix::Call(entries) => typed = call(check, node, typed, subject, entries)?,
                _ => {
                    return Err(not_built(
                        check,
                        node,
                        "this after a field written",
                        "memory.md#paths",
                    ));
                }
            }
        }
        return Ok(typed);
    }
    // `.pointer` of a constant is the address of its value in read-only
    // static data (`language/values.md`, The address of a constant).
    if let Expression::Name(name) = statement.expression(primary)
        && matches!(postfixes.peek(), Some(Postfix::Pointer))
        && addressed_local.is_none()
        && reached.is_none()
        && operation.is_none()
    {
        let written = statement.token_text(name);
        let constant = match crate::loops::local_of(check, written) {
            Some((Value::Local(local), _)) => check.is_constant(local),
            Some(_) => false,
            None => crate::resolve::member_named(check.run_mut(), written).is_some(),
        };
        if constant {
            postfixes.next();
            subjects.pop();
            let typed = crate::literals::constant_address(check, node, primary)?;
            if postfixes.peek().is_some() {
                return Err(not_built(
                    check,
                    node,
                    "a step after the address of a constant",
                    "values.md#constants-and-keys",
                ));
            }
            return Ok(typed);
        }
    }
    let mut typed = match (operation, reached, local) {
        (_, _, _) if let Some(at) = addressed_local => check.variable(Fresh::NEW, at)?,
        (_, _, _) if let Some(head) = indexed => check.variable(Fresh::NEW, head)?,
        (Some(typed), _, _) => {
            postfixes.next();
            subjects.pop();
            typed
        }
        (None, Some((block, member)), _) => crate::resolve::member(check, block, member)?,
        (None, None, Some((name, written))) => match postfixes.peek() {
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
        },
        (None, None, None) => infer(check, primary)?,
    };
    // A name and the fields after it are a place, which has an address.
    let mut place = matches!(statement.expression(primary), Expression::Name(_));
    // `x.pointer` of a local with an address is the address of its cell,
    // which its name stands for.
    if let Some(at) = addressed_local
        && matches!(postfixes.peek(), Some(Postfix::Pointer))
    {
        postfixes.next();
        subjects.pop();
        typed = check.variable(Fresh::NEW, at)?;
        place = false;
    }
    // Whether the walk is at the address of a field, which `.pointer`
    // ends (`cells.rs`, `field_address`).
    let mut addressing = false;
    while let Some(postfix) = postfixes.next() {
        let subject = subjects.pop().expect("one subject for each postfix");
        // What stands before a postfix has a name where it gives a new
        // value.
        typed = named(check, node, &subject.began(), typed)?;
        // A field of an address that `.pointer` ends, maybe after more
        // fields, is the address of the field.
        if let Postfix::Field(name) = postfix
            && ends_in_pointer(&postfixes)
            && check.pointed(typed.type_())?.is_some()
        {
            typed = crate::cells::field_address(check, node, typed, name)?;
            addressing = true;
            place = false;
            continue;
        }
        if addressing && matches!(postfix, Postfix::Pointer) {
            addressing = false;
            continue;
        }
        // A field of an address reads the cell of the field, through the
        // fields after it of records in that cell (`language/memory.md`,
        // A record in a cell).
        if let Postfix::Field(name) = postfix
            && check.pointed(typed.type_())?.is_some()
            && !matches!(check.standing(), Standing::Erased)
        {
            let mut address = crate::cells::field_address(check, node, typed, name)?;
            while let Some(Postfix::Field(next)) = postfixes.peek().copied()
                && crate::cells::has_field(check, address.type_(), next)?
            {
                postfixes.next();
                subjects.pop();
                address = crate::cells::field_address(check, node, address, next)?;
            }
            // The address is a value of the program, read again where the
            // call that reads the cell takes it.
            let value = check.value(&address)?;
            let some = match check.pointed(address.type_())? {
                Some(cell) => crate::some::fields(check, cell)?,
                None => None,
            };
            let at = crate::tokens::value_operand(check, node, value)?;
            typed = read_at(check, node, &subject.began(), at)?;
            // A field whose cell is a some-type is read packed, and the
            // path goes through to its value.
            if let Some(count) = some {
                let through = check.subject();
                typed = check.projection(Fresh::NEW, typed, &through, count as u32 - 1)?;
            }
            place = false;
            continue;
        }
        let was_place = place;
        place = place && matches!(postfix, Postfix::Field(_));
        let (name, entries) = match postfix {
            Postfix::Call(entries) => {
                typed = call(check, node, typed, subject, entries)?;
                continue;
            }
            Postfix::Field(name) if !stands_for_a_type(check, &typed)? => {
                typed = project(check, typed, subject, name)?;
                continue;
            }
            Postfix::Field(name) => {
                let entries = postfixes.next_if(|next| matches!(next, Postfix::Call(_)));
                if entries.is_some() {
                    subjects.pop();
                }
                let entries = entries.and_then(|entries| match entries {
                    Postfix::Call(entries) => Some(entries),
                    _ => None,
                });
                (Some(name), entries)
            }
            Postfix::UnnamedConstructor(entries) => (None, Some(entries)),
            // The address of a place: a local with an address, which is
            // its cell's; a field of one is the cut's (phase 24).
            Postfix::Pointer if was_place => {
                return Err(not_built(
                    check,
                    node,
                    "the address of a field of a local",
                    "memory.md#a-local-with-an-address",
                ));
            }
            Postfix::Pointer => {
                return Err(check.run_mut().error(
                    Code::NotAPlace,
                    at_node(node),
                    Message::new("`.pointer` names the address of a place, and this value has none: keep the value in a variable first"),
                ));
            }
            // An element of an array, through the address of the array:
            // that of a local with an address, or an address of one.
            Postfix::Index(index) if let Some(head) = indexed.take() => {
                let pointer = matches!(postfixes.peek(), Some(Postfix::Pointer));
                if pointer {
                    postfixes.next();
                    subjects.pop();
                }
                typed = crate::cells::element(check, node, head, index, pointer)?;
                place = false;
                continue;
            }
            Postfix::Index(_) => {
                return Err(not_built(
                    check,
                    node,
                    "an index after a field or a call",
                    "memory.md#an-index",
                ));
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
        // What stands before the dot is the type of the constructor.
        let type_ = former_applied(check, primary, typed)?;
        typed = construct(check, node, type_, Which::Name(name), entries)?;
    }
    Ok(typed)
}

/// Whether what follows is fields and then `.pointer`.
fn ends_in_pointer<'s>(postfixes: &std::iter::Peekable<std::vec::IntoIter<Postfix<'s>>>) -> bool {
    let mut ahead = postfixes.clone();
    loop {
        match ahead.next() {
            Some(Postfix::Field(_)) => {}
            Some(Postfix::Pointer) => return true,
            _ => return false,
        }
    }
}

/// A term whose type the kernel finds. A part the kernel only checks
/// against a type (`Check::inferable`) that stands as the value a field
/// is read of, a pattern opens or a `match` looks at is bound by a
/// sequence with its type, which gives its name. `began` is where its
/// walk began.
fn with_its_type(
    check: &mut Ck<'_>,
    typed: Typed<Unknown>,
    began: &luminus_kernel::Began,
) -> Elab<Typed<Unknown>> {
    if check.inferable(&typed) {
        return Ok(typed);
    }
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
    let Some(fields) = check.fields(type_)? else {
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
        let position = field_signs(check, value.type_())?.and_then(|(_, signs)| {
            signs
                .iter()
                .position(|field| field.name.as_deref() == Some(written))
        });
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
    let callee = match check.telescope_kind(&telescope)? {
        Kind::Erased => Callee::Erased,
        Kind::Runs | Kind::Tracked | Kind::Checked => Callee::Counted,
    };
    let filled = read_entries(check, node, entries, &signs, callee, Entries::Values, false)?;
    stand_at(check, at_node(node));
    let count = signs.len();
    let called = check.value(&function)?;
    let left_out = left_out_of(check, &filled);
    crate::tokens::calling(check, &telescope, &left_out, |check| {
        check.call(Fresh::NEW, function, &subject, count, |check, parameter| {
            let position = parameter.position;
            // The fuel of a loop that reads a binder given last is given
            // last too.
            if filled[position].is_none()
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

/// Which binders the entries of a call leave out: those with no entry
/// and those given `_`.
fn left_out_of(check: &Ck<'_>, filled: &[Option<Node>]) -> Vec<bool> {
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
/// and the function a binder so named, and the next binder that writes
/// no default otherwise. A binder none fills is left out, as in a call
/// of the source.
pub(crate) fn call_written(
    check: &mut Ck<'_>,
    node: Node,
    function: Typed<Unknown>,
    operands: Vec<(Option<&str>, Operand)>,
) -> Elab<Typed<Unknown>> {
    let telescope = check.telescope(function.type_())?;
    let signs = check.signature(&telescope)?;
    let mut filled: Vec<Option<Operand>> = (0..signs.len()).map(|_| None).collect();
    let mut by_position = Vec::new();
    for (name, operand) in operands {
        let named = name.and_then(|name| {
            signs
                .iter()
                .position(|sign| sign.name.as_deref() == Some(name))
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

/// The rule of a call over operands the checker gives, as
/// `call_written`, of a function walked since `subject` was asked.
pub(crate) fn call_with(
    check: &mut Ck<'_>,
    node: Node,
    function: Typed<Unknown>,
    subject: Subject,
    operands: Vec<(Option<&str>, Operand)>,
) -> Elab<Typed<Unknown>> {
    let telescope = check.telescope(function.type_())?;
    let signs = check.signature(&telescope)?;
    let mut filled: Vec<Option<Operand>> = (0..signs.len()).map(|_| None).collect();
    for (name, operand) in operands {
        let named = name.and_then(|name| {
            signs
                .iter()
                .position(|sign| sign.name.as_deref() == Some(name))
        });
        match (name, named.filter(|position| filled[*position].is_none())) {
            (_, Some(position)) => filled[position] = Some(operand),
            // An operand with no name fills the first binder left.
            (None, None) => match filled.iter().position(Option::is_none) {
                Some(position) => filled[position] = Some(operand),
                None => return Err(Stop::from(luminus_kernel::Wrong::ArgumentCount)),
            },
            (Some(_), None) => {
                return Err(check.run_mut().error(
                    Code::NoSuchField,
                    at_node(operand.node()),
                    Message::new("the loop has no invariant of this name"),
                ));
            }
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
            // last too.
            if filled[position].is_none()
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

/// The type a constructor is asked of, where a former stands before the
/// dot: the former as applied, or with every parameter left out, each
/// found as a binder a call leaves out is.
fn former_applied<'s>(
    check: &mut Ck<'s>,
    former: Node,
    typed: Typed<Unknown>,
) -> Elab<Expected<Unknown>> {
    let value = check.value(&typed)?;
    let weak = check.weak_head(value)?;
    let (Shape::Rigid(_, None), _) = check.shape(weak)? else {
        return Ok(check.as_expected(&typed)?);
    };
    let type_ = typed.type_();
    let weak_type = check.weak_head(type_)?;
    let (Shape::FunctionType, _) = check.shape(weak_type)? else {
        return Ok(check.as_expected(&typed)?);
    };
    let telescope = check.telescope(type_)?;
    let signs = check.signature(&telescope)?;
    let subject = check.subject();
    let count = signs.len();
    let applied = check.call(Fresh::NEW, typed, &subject, count, |check, parameter| {
        let position = parameter.position;
        argument(check, former, None, parameter, &signs[position])
    })?;
    Ok(check.as_expected(&applied)?)
}

/// A constructor of the type expected, with its entries: the parameters of
/// the type are those the type expected gives, and the entries are the
/// fields.
fn construct<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Expected<Unknown>,
    name: Which,
    entries: Option<Children<'s>>,
) -> Elab<Typed<Unknown>> {
    // A some-type is the one tuple type a constructor goes through.
    if let Some(count) = crate::some::fields(check, expected.type_())? {
        return crate::some::through(check, node, expected, count, |check, asked| {
            check.nested(|check| construct(check, node, asked, name, entries))
        });
    }
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(check, node, expected.type_(), name)?;
    let declared = head.type_();
    let weak = check.weak_head(declared)?;
    let callee = builds(check, expected.type_())?;
    let entries = entries.into_iter().flatten();
    let (Shape::FunctionType, _) = check.shape(weak)? else {
        read_entries(check, node, entries, &[], callee, Entries::Values, true)?;
        return checked(check, node, head, expected);
    };
    let telescope = check.telescope(declared)?;
    let signs = check.signature(&telescope)?;
    let of_fields = signs.get(count..).unwrap_or(&[]);
    let fields = read_entries(
        check,
        node,
        entries,
        of_fields,
        callee,
        Entries::Values,
        true,
    )?;
    let subject = check.subject();
    let count_all = signs.len();
    let mut left_out = vec![parameters.is_none(); count.min(count_all)];
    left_out.extend(left_out_of(check, &fields));
    let built = crate::tokens::calling(check, &telescope, &left_out, |check| {
        check.call(Fresh::NEW, head, &subject, count_all, |check, parameter| {
            let position = parameter.position;
            match parameters.filter(|_| position < count) {
                Some(parameters) => {
                    let value = check.argument_at(parameters, position)?;
                    Ok(Argument::Given(
                        check.written_back(value, parameter.expected)?,
                    ))
                }
                None => argument(
                    check,
                    node,
                    fields[position - count],
                    parameter,
                    &signs[position],
                ),
            }
        })
    })?;
    checked(check, node, built, expected)
}

/// The constructor of that number of the type expected, over the one
/// field `field` writes against the type the constructor asks: what a
/// literal of a `type` whose values are written with a number stands
/// for, as a negative number at the `Integer`.
pub(crate) fn construct_numbered(
    check: &mut Ck<'_>,
    node: Node,
    expected: Expected<Unknown>,
    number: u32,
    field: impl FnOnce(&mut Ck<'_>, Expected<Unknown>) -> Elab<Typed<Unknown>> + Send,
) -> Elab<Typed<Unknown>> {
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(check, node, expected.type_(), Which::Numbered(number))?;
    let telescope = check.telescope(head.type_())?;
    let signs = check.signature(&telescope)?;
    let subject = check.subject();
    let mut field = Some(field);
    let count_all = signs.len();
    let built = check.call(Fresh::NEW, head, &subject, count_all, |check, parameter| {
        let position = parameter.position;
        match parameters.filter(|_| position < count) {
            Some(parameters) => {
                let value = check.argument_at(parameters, position)?;
                Ok(check.written_back(value, parameter.expected)?)
            }
            None => match field.take() {
                Some(field) => {
                    let typed = field(check, parameter.expected)?;
                    checked(check, node, typed, parameter.expected)
                }
                None => Err(Stop::from(luminus_kernel::Wrong::ArgumentCount)),
            },
        }
    })?;
    checked(check, node, built, expected)
}

/// The address of a block, as `Elaboration::sees` is told it.
pub(crate) fn address(block: Option<&std::sync::Arc<luminus_terms::Block>>) -> Option<usize> {
    block.map(|block| std::sync::Arc::as_ptr(block) as usize)
}

/// Which constructor of the type expected a value is written with.
#[derive(Clone, Copy)]
enum Which {
    /// The one of that name, or the one with no name.
    Name(Option<Token>),
    /// The only one the type has: what a block with no value gives.
    Only,
    /// The one of that number: what a literal of the type stands for.
    Numbered(u32),
}

/// The constructor a value is written with, found in the type expected.
struct Constructing {
    /// The mention of the constructor.
    head: Typed<Unknown>,
    /// How many of its binders are parameters of the type.
    count: usize,
    /// The arguments of the type expected, which give those parameters.
    parameters: Option<luminus_kernel::Arguments>,
}

/// The number of a field of the record a local holds, by its name.
fn field_number(
    check: &mut Ck<'_>,
    local: luminus_kernel::Local<Unknown>,
    name: Token,
) -> Elab<Option<(u32, ())>> {
    let type_ = check.local_type(local);
    let Some((_, signs)) = field_signs(check, type_)? else {
        return Ok(None);
    };
    let written = check.run().statement.token_text(name);
    Ok(signs
        .iter()
        .position(|sign| sign.name.as_deref() == Some(written))
        .map(|number| (number as u32, ())))
}

/// A record of a type from its fields, each a part walked apart: the
/// tuple, or the one constructor of the `type` at the parameters the type
/// gives, checked in one go (`records.rs`).
pub(crate) fn record_of(
    check: &mut Ck<'_>,
    node: Node,
    type_: Value<Unknown>,
    parts: Vec<Operand>,
) -> Elab<Typed<Unknown>> {
    let written = check.written_typed(type_)?;
    let expected = check.as_expected(&written)?;
    if matches!(check.weak_head(type_)?, Value::TupleType(_)) {
        let mut parts: Vec<Option<Operand>> = parts.into_iter().map(Some).collect();
        let count = parts.len();
        return check.tuple(Fresh::NEW, expected, count, |check, parameter| {
            let Some(Operand::Walked { node: at, part }) = parts[parameter.position].take() else {
                return Err(Stop::from(luminus_kernel::Wrong::Malformed));
            };
            stand_at(check, at_node(at));
            checked(check, at, part.part(), parameter.expected)
        });
    }
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(check, node, type_, Which::Only)?;
    let mut operands: Vec<(Option<&str>, Operand)> = Vec::with_capacity(count + parts.len());
    for position in 0..count {
        let Some(parameters) = parameters else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let value = check.argument_at(parameters, position)?;
        let part = check.walked_apart(|check| Ok::<_, Stop>(check.written_typed(value)?))?;
        operands.push((None, Operand::Walked { node, part }));
    }
    operands.extend(parts.into_iter().map(|part| (None, part)));
    let subject = check.subject();
    let built = call_with(check, node, head, subject, operands)?;
    checked(check, node, built, expected)
}

/// Finds the constructor of a name among those of the type expected. It
/// stands apart from `construct`, which nests once for each level of a
/// value written with constructors, so that the frame of that walk holds
/// none of this.
#[inline(never)]
fn constructing(
    check: &mut Ck<'_>,
    node: Node,
    expected: Value<Unknown>,
    which: Which,
) -> Elab<Constructing> {
    let statement = check.run().statement;
    let written = match which {
        Which::Name(name) => name.map(|name| statement.token_text(name)),
        Which::Only | Which::Numbered(_) => None,
    };
    let weak = check.weak_head(expected)?;
    let (shape, _) = check.shape(weak)?;
    let (mentioned, parameters) = match shape {
        Shape::Rigid(mentioned, parameters) => (mentioned, parameters),
        Shape::Unknown { .. } => {
            return Err(check.run_mut().error(
                Code::ConstructorWithoutType,
                at_node(node),
                Message::new(""),
            ));
        }
        _ => return Err(unknown_constructor(check, node, written, &[])),
    };
    let Some(constructors) = check
        .run()
        .constructors(mentioned.block, mentioned.member)
        .map(<[Constructor]>::to_vec)
    else {
        // A declared former: no constructor, and no value of every
        // entry left out.
        return Err(match which {
            Which::Only => no_value(check, node),
            Which::Name(_) | Which::Numbered(_) => unknown_constructor(check, node, written, &[]),
        });
    };
    let number = match which {
        Which::Name(_) => constructors
            .iter()
            .position(|constructor| constructor.name.as_deref() == written),
        Which::Only => (constructors.len() == 1).then_some(0),
        Which::Numbered(number) => {
            Some(number as usize).filter(|number| *number < constructors.len())
        }
    };
    let Some(number) = number else {
        return Err(match which {
            Which::Name(_) | Which::Numbered(_) => {
                unknown_constructor(check, node, written, &constructors)
            }
            Which::Only => no_value(check, node),
        });
    };
    let constructor = &constructors[number];
    check
        .run_mut()
        .may_write(address(mentioned.block), constructor, at_node(node))?;
    // The parameters of the type come from the type expected; its
    // indices are what the constructor gives.
    let count = check
        .fields_at(expected, number as u32)?
        .map_or(0, |telescope| telescope.given() as usize);

    let target = match mentioned.block {
        None => Target::Own(constructor.member),
        Some(block) => check.run_mut().import(block, constructor.member),
    };
    let head = check.mention(Fresh::NEW, target)?;
    Ok(Constructing {
        head,
        count,
        parameters,
    })
}

pub(crate) fn unknown_constructor(
    check: &mut Ck<'_>,
    node: Node,
    written: Option<&str>,
    constructors: &[Constructor],
) -> Stop {
    let known = constructors
        .iter()
        .map(|constructor| text(constructor.name.as_deref().unwrap_or("")))
        .collect();
    check.run_mut().error(
        Code::UnknownConstructor,
        at_node(node),
        Message::new("the type expected here has no constructor `.{name}`; it has: {constructors}")
            .with("name", text(written.unwrap_or("")))
            .with("constructors", Named::List(known)),
    )
}

/// The mark, whether it is `constant`, and the type of a type written
/// at the head of a binder or of a statement (`marks.rs`).
pub(crate) fn marked_type(check: &Ck<'_>, declared_type: Node) -> (Option<Class>, bool, Node) {
    marking(check.run().statement, declared_type).of_binder(declared_type)
}

/// A binder of a list of the source, as its rule sees it.
#[derive(Clone, Copy)]
pub(crate) enum Item {
    /// A binder the list writes.
    Binder(Node),
    /// A `_` in the place of an argument in the type of the binder that
    /// follows: a binder with no name, found at each call
    /// (`language/syntax.md`, `_` in a signature).
    Hole(Node),
    /// A local of the scope a member a block binds closes over, by its
    /// place among `Elaboration::closed`, with the node of the member
    /// (`local.rs`).
    Closed(u32, Node),
}

impl Item {
    pub(crate) fn node(self) -> Node {
        match self {
            Self::Binder(node) | Self::Hole(node) | Self::Closed(_, node) => node,
        }
    }
}

/// The binders of a list as they are written, with none added.
pub(crate) fn as_written(binders: &[Node]) -> Vec<Item> {
    binders.iter().copied().map(Item::Binder).collect()
}

/// The binders of a signature: each `_` in the place of an argument in
/// the type of a binder is a binder of its own before it. O(the nodes of
/// the types down to their arguments).
fn of_signature(check: &Ck<'_>, binders: &[Node]) -> Vec<Item> {
    let statement = check.run().statement;
    let mut items = Vec::with_capacity(binders.len());
    let mut holes = Vec::new();
    for &binder in binders {
        match statement.binder(binder) {
            BinderForm::Binder { declared_type, .. } => {
                argument_holes(statement, declared_type, &mut holes);
                items.extend(holes.drain(..).map(Item::Hole));
            }
            // `...` is no binder: the declaration states where it stands
            // (`variadic_place`).
            BinderForm::Variadic => continue,
            _ => {}
        }
        items.push(Item::Binder(binder));
    }
    items
}

/// The node of a binder of the function type written at `node`, by its
/// number among the binders of the type: a binder or a `_`.
pub(crate) fn signature_binder(check: &Ck<'_>, node: Node, position: u32) -> Option<Node> {
    let statement = check.run().statement;
    let Expression::Function { binders, .. } = statement.expression(node) else {
        return None;
    };
    let binders: Vec<Node> = binders.collect();
    match of_signature(check, &binders).get(position as usize)? {
        Item::Binder(node) | Item::Hole(node) => Some(*node),
        Item::Closed(..) => None,
    }
}

/// How many binders of the function type written at `node` stand before
/// its `...`, where it writes one: those its signature has, `_` in the
/// place of an argument included.
pub(crate) fn variadic_place(check: &Ck<'_>, node: Node) -> Option<u32> {
    let statement = check.run().statement;
    let Expression::Function { binders, .. } = statement.expression(node) else {
        return None;
    };
    let binders: Vec<Node> = binders.collect();
    let at = binders
        .iter()
        .position(|&binder| matches!(statement.binder(binder), BinderForm::Variadic))?;
    Some(of_signature(check, &binders[..at]).len() as u32)
}

/// The `_` that stand in the place of an argument in a type: an entry of
/// a call, at any depth of calls, in the order they are written. A walk
/// with a stack of its own, so calls nested in their arguments nest
/// nothing.
fn argument_holes(statement: luminus_syntax::Statement<'_>, node: Node, holes: &mut Vec<Node>) {
    // Each node with whether it is an entry of a call.
    let mut pending = vec![(node, false)];
    while let Some((node, entry)) = pending.pop() {
        match statement.expression(node) {
            Expression::Hole if entry => holes.push(node),
            Expression::Marked { operand, .. } => pending.push((operand, false)),
            Expression::Operand { primary, postfixes } => {
                // What is pushed last is read first.
                let first = pending.len();
                pending.push((primary, false));
                for postfix in postfixes {
                    let (Postfix::Call(entries) | Postfix::UnnamedConstructor(entries)) =
                        statement.postfix(postfix)
                    else {
                        continue;
                    };
                    let values = entries
                        .into_iter()
                        .map(|entry| statement.entry(entry).value);
                    pending.extend(values.map(|value| (value, true)));
                }
                pending[first..].reverse();
            }
            _ => {}
        }
    }
}

/// The binders of the source of a function type or of a tuple type, as
/// the three parts their rule asks of its driver.
pub(crate) struct SourceBinders<'a> {
    binders: &'a [Item],
    /// Where the binders of the function whose result these are start in
    /// the scope: a bare name then names one of them.
    parameters: Option<usize>,
}

impl<'a> SourceBinders<'a> {
    pub(crate) fn new(check: &mut Ck<'_>, binders: &'a [Item]) -> Self {
        Self {
            binders,
            parameters: check.run_mut().of_statement.result_parameters.take(),
        }
    }

    /// The name of a binder, as the block holds it.
    pub(crate) fn name(&self, check: &mut Ck<'_>, position: usize) -> Option<luminus_terms::Name> {
        let written = self.written_name(check, position)?;
        Some(check.run_mut().writer.name(written))
    }

    /// The name a binder writes, where it writes one.
    fn written_name<'s>(&self, check: &Ck<'s>, position: usize) -> Option<&'s str> {
        let statement = check.run().statement;
        match self.binders[position] {
            Item::Hole(_) => None,
            Item::Closed(index, _) => Some(check.run().closed[index as usize].name),
            Item::Binder(binder) => match statement.binder(binder) {
                BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
                    Some(statement.token_text(name))
                }
                _ => None,
            },
        }
    }

    /// The type of a binder: the one it writes, or, for a bare name of a
    /// result, the type and the mark of the parameter of that name.
    pub(crate) fn binder(&self, check: &mut Ck<'_>, position: usize) -> Elab<BinderPart<Unknown>> {
        let statement = check.run().statement;
        let name = self.name(check, position);
        let binder = match self.binders[position] {
            Item::Binder(binder) => binder,
            Item::Hole(hole) => {
                // Its type is what the walk of the binder after it asks of
                // the `_`.
                let type_ = unknown_type(check, at_node(hole))?;
                return Ok(BinderPart {
                    name,
                    mark: None,
                    constant: false,
                    type_,
                });
            }
            // A local the member closes over: its type written over the
            // binders before it that stand for locals, a key a key and
            // any other erased; a call fills it, so it has no name.
            Item::Closed(index, _) => {
                let run = check.run();
                let closed = run.closed[index as usize];
                let naming: Vec<(luminus_kernel::Local<Unknown>, u32)> = run.closed
                    [..index as usize]
                    .iter()
                    .filter_map(|before| before.level.map(|level| (before.local, level)))
                    .collect();
                let type_ = check.written_typed_naming(closed.type_, &naming)?;
                let (mark, constant) = match closed.of_former {
                    true => (None, false),
                    false => ((!closed.constant).then_some(Class::Ghost), closed.constant),
                };
                return Ok(BinderPart {
                    name: None,
                    mark,
                    constant,
                    type_,
                });
            }
        };
        match statement.binder(binder) {
            BinderForm::Binder { declared_type, .. } => {
                let (mark, constant, type_node) = marked_type(check, declared_type);
                // A fact the type leaves out is found among the binders
                // before this one, while they are in scope.
                let since = crate::unify::Since::begin(check);
                let type_ = written_type(check, type_node)?;
                crate::unify::settle_hypotheses(check, since)?;
                // What the rule says of the mark is said at the type as
                // written.
                stand_at(check, at_node(declared_type));
                Ok(BinderPart {
                    name,
                    mark,
                    constant,
                    type_,
                })
            }
            BinderForm::Given { name: given, .. } => {
                let run = check.run();
                let written = statement.token_text(given);
                let parameter = run
                    .find_depth(written)
                    .filter(|depth| self.parameters.is_some_and(|from| *depth >= from))
                    .map(|depth| &run.scope[depth]);
                let Some((Value::Local(local), mark)) =
                    parameter.map(|entry| (entry.local, run.binders[entry.binder as usize].mark))
                else {
                    return Err(check.run_mut().error(
                        Code::TupleValueWhereTypeIsExpected,
                        at_token(given),
                        Message::new("`{name}` names no parameter: a field is `name: type`")
                            .with("name", text(written)),
                    ));
                };
                let type_value = check.local_type(local);
                let type_ = check.written_typed(type_value)?;
                stand_at(check, at_token(given));
                Ok(BinderPart {
                    name,
                    mark,
                    constant: false,
                    type_,
                })
            }
            _ => Err(not_built(
                check,
                binder,
                "this binder",
                "syntax.md#functions",
            )),
        }
    }

    /// What a binder writes for a call that leaves it out: nothing, `= _`,
    /// or a default, which has the type of the binder.
    pub(crate) fn default(
        &self,
        check: &mut Ck<'_>,
        position: usize,
        asked: Expected<Unknown>,
    ) -> Elab<DefaultPart<Unknown>> {
        let statement = check.run().statement;
        let binder = match self.binders[position] {
            Item::Binder(binder) => binder,
            Item::Hole(hole) => {
                stand_at(check, at_node(hole));
                return Ok(DefaultPart::Found);
            }
            Item::Closed(..) => return Ok(DefaultPart::Written),
        };
        let (BinderForm::Binder { default, .. } | BinderForm::Given { default, .. }) =
            statement.binder(binder)
        else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let default = match default {
            None => DefaultPart::Written,
            Some(node) if matches!(statement.expression(node), Expression::Hole) => {
                DefaultPart::Found
            }
            Some(node) => DefaultPart::Given(check_against(check, node, asked)?),
        };
        // What the rule says of the default is said at the binder.
        stand_at(check, at_node(binder));
        Ok(default)
    }

    /// Brings the variable of a binder into scope, with the mark it
    /// writes.
    pub(crate) fn bound(&self, check: &mut Ck<'_>, position: usize, local: Value<Unknown>) {
        let written = self.written_name(check, position);
        let mark = match self.binders[position] {
            Item::Binder(binder) => match check.run().statement.binder(binder) {
                BinderForm::Binder { declared_type, .. } => marked_type(check, declared_type).0,
                BinderForm::Given { name, .. } => {
                    let run = check.run();
                    let text = run.statement.token_text(name);
                    run.find(text)
                        .and_then(|entry| run.binders[entry.binder as usize].mark)
                }
                _ => None,
            },
            Item::Hole(_) => None,
            Item::Closed(index, _) => {
                let run = check.run_mut();
                let level = run.scope.len() as u32;
                let closed = &mut run.closed[index as usize];
                closed.level = Some(level);
                (!closed.constant && !closed.of_former).then_some(Class::Ghost)
            }
        };
        let run = check.run_mut();
        if let (Item::Hole(hole), Value::Local(local)) = (self.binders[position], local) {
            run.of_statement
                .signature_holes
                .push((hole, run.scope.len() as u32, local));
        }
        run.enter_marked(written, local, mark);
    }
}

/// The rule of a function type over the binders of the source, with what
/// gives the result: the type typed, and its kind, the one `stated` or
/// the one the rule finds. `builds` says the binders are the fields of a
/// constructor. The scope is left as it was found.
pub(crate) fn binders_to<'s>(
    check: &mut Ck<'s>,
    stated: Option<Kind>,
    builds: bool,
    binders: &[Item],
    result: impl FnOnce(&mut Ck<'s>) -> Elab<Typed<Unknown>> + Send,
) -> Elab<(Typed<Unknown>, Kinded<Unknown>)> {
    let run = check.run_mut();
    let depth = run.scope.len();
    let holes = run.of_statement.signature_holes.len();
    let source = SourceBinders::new(check, binders);
    let typed = check.function_type(
        Fresh::NEW,
        binders.len(),
        stated,
        builds,
        |check, position, _| source.binder(check, position),
        |check, position, _, asked| source.default(check, position, asked),
        |check, position, local| source.bound(check, position, local),
        |check, _| {
            check.run_mut().of_statement.result_parameters = Some(depth);
            // A fact the result leaves out is found among the binders,
            // while they are in scope.
            let since = crate::unify::Since::begin(check);
            let result = result(check);
            check.run_mut().of_statement.result_parameters = None;
            let result = result?;
            crate::unify::settle_hypotheses(check, since)?;
            Ok::<_, Stop>(result)
        },
    );
    let run = check.run_mut();
    run.leave(depth);
    run.of_statement.signature_holes.truncate(holes);
    typed
}

/// The rule of a tuple type over the binders of the source: the type
/// typed. Where it is the result of a function, a `_` in the place of an
/// argument is a field with no name. The scope is left as it was found.
fn tuple_type(check: &mut Ck<'_>, binders: &[Node]) -> Elab<Typed<Unknown>> {
    let run = check.run_mut();
    let depth = run.scope.len();
    let holes = run.of_statement.signature_holes.len();
    let binders = &if run.of_statement.result_parameters.is_some() {
        of_signature(check, binders)
    } else {
        as_written(binders)
    };
    let source = SourceBinders::new(check, binders);
    let typed = check.tuple_type(
        Fresh::NEW,
        binders.len(),
        |check, position, _| source.binder(check, position),
        |check, position, _, asked| source.default(check, position, asked),
        |check, position, local| source.bound(check, position, local),
    );
    let run = check.run_mut();
    run.leave(depth);
    run.of_statement.signature_holes.truncate(holes);
    typed
}

/// The rule of a tuple over the entries of the source, against the tuple
/// type expected.
fn tuple<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let weak = check.weak_head(expected.type_())?;
    let mut opened = None;
    let signs = match check.shape(weak)? {
        (Shape::TupleType, weak) => {
            let telescope = check.open(weak)?;
            opened = Some(telescope);
            check.signature(&telescope)?
        }
        (Shape::Unknown { .. }, _) => {
            let typed = tuple_of_its_fields(check, node, entries)?;
            return checked(check, node, typed, expected);
        }
        // A proof of an equality that stands for a tuple of proofs: its
        // fields have the names of the fields compared, and each is
        // written.
        _ => match check.proof_fields(weak)? {
            Some(telescope) => check
                .signature(&telescope)?
                .into_iter()
                .skip(telescope.given() as usize)
                .map(|sign| Sign {
                    mark: None,
                    asked: Asked::Written,
                    ..sign
                })
                .collect(),
            None => return Err(luminus_kernel::Wrong::TupleUnexpected.into()),
        },
    };
    let callee = builds(check, expected.type_())?;
    let fields = read_entries(check, node, entries, &signs, callee, Entries::Values, true)?;
    let count = signs.len();
    let fill = |check: &mut Ck<'_>| {
        check.tuple(Fresh::NEW, expected, count, |check, parameter| {
            let position = parameter.position;
            argument(check, node, fields[position], parameter, &signs[position])
        })
    };
    match opened {
        Some(telescope) => {
            let left_out = left_out_of(check, &fields);
            crate::tokens::calling(check, &telescope, &left_out, fill)
        }
        None => fill(check),
    }
}

/// A tuple with no type to take: it makes its own from its fields, each
/// `name = e` or a bare local. A field's type is the type of its value,
/// and where that type names a local an earlier field holds bare, it
/// names that field. Where several fields hold the local, it names the
/// first, and the type gains, after the last of them, an erased field
/// with no name for each other one, stating that it equals the first
/// (`language/syntax.md`, Tuple types). O(the fields and the types
/// written), beside one read of each later type for each local held
/// twice.
pub(crate) fn tuple_of_its_fields<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
) -> Elab<Typed<Unknown>> {
    let statement = check.run().statement;
    let mut fields: Vec<TupleField<'s>> = Vec::new();
    for entry in entries {
        let form = statement.entry(entry);
        let bare = match statement.expression(form.value) {
            Expression::Name(name) => Some(name),
            _ => None,
        };
        let Some(name) = form.name.or(bare) else {
            return Err(check.run_mut().error(
                Code::CannotInfer,
                at_node(form.value),
                Message::new(
                    "a field of a tuple with no type to take is `name = e` or a bare local: declare the type",
                ),
            ));
        };
        let began = check.began();
        // The field stands in the tuple once its type is made: what its
        // walk uses is counted there.
        let walked = check.walked_apart(|check| infer(check, form.value))?;
        let typed = named(check, form.value, &began, walked.part())?;
        let value = check.value(&typed)?;
        let held = match (bare, check.force(value)?) {
            (Some(_), Value::Local(local)) => Some(local),
            _ => None,
        };
        fields.push(TupleField {
            name: statement.token_text(name),
            type_: typed.type_(),
            part: Some(FieldPart::Walked(
                typed
                    .walked()
                    .map_err(|_| luminus_kernel::Wrong::Malformed)?,
            )),
            value,
            held,
        });
    }
    tuple_of(check, node, fields, false)
}

/// A field of a tuple that makes its own type: its name, the field, its
/// type and its value, and the local it holds bare.
pub(crate) struct TupleField<'s> {
    pub(crate) name: &'s str,
    pub(crate) part: Option<FieldPart>,
    pub(crate) type_: Value<Unknown>,
    pub(crate) value: Value<Unknown>,
    pub(crate) held: Option<luminus_kernel::Local<Unknown>>,
}

/// What a field of a tuple that makes its own type holds: a part walked
/// apart. A field with none is the place a pattern bound, used where the
/// field stands.
pub(crate) enum FieldPart {
    Walked(luminus_kernel::Walked<Unknown>),
}

/// The tuple of these fields, with the type it makes of them. `uses`
/// says that no walk said yet that a field holds its local: the tuple
/// says it where the field stands.
pub(crate) fn tuple_of<'s>(
    check: &mut Ck<'s>,
    node: Node,
    mut fields: Vec<TupleField<'s>>,
    uses: bool,
) -> Elab<Typed<Unknown>> {
    type Field<'s> = TupleField<'s>;
    let _environment = check.run().writer.environment_now();
    // A local that several fields hold, and that the type of a field
    // after the first of them names, is named by the first: after the
    // last, a field states that each other one equals the first.
    // `equal_to` holds, for such a field, the two fields it is about.
    let mut equal_to: Vec<Option<(usize, usize)>> = vec![None; fields.len()];
    let mut at = 0;
    while at < fields.len() {
        let position = at;
        at += 1;
        let Some(held) = fields[position].held else {
            continue;
        };
        let holds = |field: &Field<'s>| field.held == Some(held);
        if fields[..position].iter().any(holds) {
            continue;
        }
        let others: Vec<usize> = (position + 1..fields.len())
            .filter(|other| holds(&fields[*other]))
            .collect();
        let Some(&last) = others.last() else {
            continue;
        };
        let mut names_it = false;
        for later in &fields[position + 1..] {
            if check.names_local(later.type_, held)? {
                names_it = true;
                break;
            }
        }
        if !names_it {
            continue;
        }
        let (of, value) = (fields[position].type_, fields[position].value);
        for (added, other) in others.iter().enumerate() {
            let after = last + 1 + added;
            let stated = equal_in_file(check, node, [of, value, value])?;
            // The proof stands in its field once the type is made.
            let proof = check.walked_apart(|check| reflexivity(check, stated))?;
            let proved = check.walked_value(&proof)?;
            fields.insert(
                after,
                TupleField {
                    name: "",
                    part: Some(FieldPart::Walked(proof)),
                    type_: stated,
                    value: proved,
                    held: None,
                },
            );
            equal_to.insert(after, Some((position, *other)));
        }
    }
    let depth = check.run().scope.len();
    let mut named = Vec::new();
    // The type of each field of the type written so far; its variable is
    // the entry of the scope its binder made.
    let mut types: Vec<Value<Unknown>> = Vec::new();
    let tuple_type = check.tuple_type(
        Fresh::NEW,
        fields.len(),
        |check, position, _| {
            let (name, type_) = (fields[position].name, fields[position].type_);
            let typed = match equal_to[position] {
                // The other field equals the first, at the type of the
                // first.
                Some((first, other)) => {
                    let binder = |field: usize| check.run().scope[depth + field].local;
                    let sides = [types[first], binder(other), binder(first)];
                    let stated = equal_in_file(check, node, sides)?;
                    check.written_typed(stated)?
                }
                None => {
                    // Each local a field before holds names the binder of
                    // the first field that holds it.
                    let mut naming: Vec<(luminus_kernel::Local<Unknown>, u32)> = Vec::new();
                    for (before, field) in fields[..position].iter().enumerate() {
                        if let Some(held) = field.held
                            && !naming.iter().any(|(named, _)| *named == held)
                        {
                            naming.push((held, (depth + before) as u32));
                        }
                    }
                    let term = quote_naming(check, type_, QuoteTarget::Here, &naming, &mut named)
                        .map_err(escaped)?;
                    let environment = check.run().writer.environment_now();
                    check.infer(term, environment)?
                }
            };
            let type_value = check.value(&typed)?;
            types.push(type_value);
            // A field whose value is a local held `ghost` is marked so,
            // where its type does not already say it.
            let run = check.run();
            let held_ghost = fields[position]
                .held
                .and_then(|local| run.locals.get(&local))
                .is_some_and(|binder| run.binders[*binder as usize].mark == Some(Class::Ghost));
            let mark = (held_ghost
                && !matches!(
                    check.held(None, type_value, luminus_kernel::Held::Linear),
                    Ok(luminus_kernel::Held::Ghost)
                ))
            .then_some(Class::Ghost);
            let name = equal_to[position]
                .is_none()
                .then(|| check.run_mut().writer.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_: typed,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.run_mut().enter(None, local),
    );
    check.run_mut().leave(depth);
    let expected = check.as_expected(&tuple_type?)?;
    let count = fields.len();
    check.tuple(Fresh::NEW, expected, count, |check, parameter| {
        let field = &mut fields[parameter.position];
        let (part, held) = (field.part.take(), field.held);
        // A field a pattern bound is its place, used where it stands.
        let typed = match (part, uses, held) {
            (Some(FieldPart::Walked(walked)), _, _) => walked.part(),
            (None, true, Some(local)) => check.variable(Fresh::NEW, local)?,
            _ => return Err(luminus_kernel::Wrong::Malformed.into()),
        };
        checked(check, node, typed, parameter.expected)
    })
}

/// The `Equal` declared in the file at a type and two sides; an error
/// that names the declaration where there is none.
pub(crate) fn equal_in_file(
    check: &mut Ck<'_>,
    node: Node,
    sides: [Value<Unknown>; 3],
) -> Elab<Value<Unknown>> {
    let equal = match known_name(check, Name::Equal)? {
        Some(former) => {
            let former = check.value(&former)?;
            check.equal(former, sides)?
        }
        None => None,
    };
    equal.ok_or_else(|| {
        check.run_mut().error(
            Code::UnknownName,
            at_node(node),
            Message::new(
                "the checker states an `Equal` here: declare `Equal`, with `Unit` and `Empty`, before it",
            ),
        )
    })
}

/// The proof that a value of a type equals itself: the one constructor
/// of `Equal` at `stated`, which is `Equal(of, value, value)`.
fn reflexivity(check: &mut Ck<'_>, stated: Value<Unknown>) -> Elab<Typed<Unknown>> {
    let (Shape::Rigid(mentioned, Some(arguments)), _) = check.shape(stated)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Some(constructor) = check
        .run()
        .constructors(mentioned.block, mentioned.member)
        .and_then(|constructors| constructors.first())
        .map(|constructor| constructor.member)
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    // The constructor takes the parameters of the type: its type and
    // its first side.
    let count = check
        .fields_at(stated, 0)?
        .map_or(0, |telescope| telescope.given() as usize);
    let target = match mentioned.block {
        None => Target::Own(constructor),
        Some(block) => check.run_mut().import(block, constructor),
    };
    let head = check.mention(Fresh::NEW, target)?;
    if count == 0 {
        return Ok(head);
    }
    let subject = check.subject();
    let proof = check.call(Fresh::NEW, head, &subject, count, |check, parameter| {
        let given = check.argument_at(arguments, parameter.position)?;
        Ok::<_, Stop>(check.written_back(given, parameter.expected)?)
    })?;
    Ok(proof)
}

/// The statements of a block being written as one sequence, and the frame
/// of the kernel's sequence its names fill.
pub(crate) struct Writing<'s> {
    pub(crate) sequence: Sequence<Unknown>,
    /// The names the statement in work bound, to refuse one bound twice.
    in_statement: Vec<&'s str>,
    /// What the parts bound in front of its statements hold: where one
    /// gives a new value, or leans on a member not decided yet, the
    /// sequence does, to whatever it stands in.
    pub(crate) holds: luminus_kernel::Holds<Unknown>,
    /// Where the statement in work began: what is bound in front of it
    /// stands there (`Check::in_front`).
    pub(crate) statement: luminus_kernel::StatementDepth,
    /// Which sequence of the definition it is: a statement reserved in
    /// front in it is settled once its part is walked (`front::settle`).
    pub(crate) serial: u32,
    /// How deep the scope was where it began.
    pub(crate) depth: usize,
}

impl<'s> Writing<'s> {
    /// A sequence of `names` names or more, of the type expected of it
    /// where one is.
    pub(crate) fn new(
        check: &mut Ck<'s>,
        names: usize,
        expected: Option<Expected<Unknown>>,
    ) -> Self {
        let run = check.run_mut();
        let serial = run.sequences_ended.len() as u32;
        run.sequences_ended.push(false);
        Self {
            sequence: check.sequence(Fresh::NEW, expected, names.max(1)),
            in_statement: Vec::new(),
            holds: luminus_kernel::Holds::default(),
            statement: check.statement_depth(),
            serial,
            depth: check.run().scope.len(),
        }
    }

    /// Makes room for `names` more names: where the frame has none left,
    /// a frame twice as large goes on inside it.
    pub(crate) fn reserve(&mut self, check: &mut Ck<'s>, names: usize) {
        check.room(&mut self.sequence, names);
    }

    /// A statement that binds a part the walk makes in its value, of a
    /// type found for it, to a name or to none: a place a pattern took.
    /// The answer is the level of its binder.
    pub(crate) fn bind_place(
        &mut self,
        check: &mut Ck<'s>,
        value: impl FnOnce(&mut Ck<'s>) -> Elab<Typed<Unknown>>,
        type_: Value<Unknown>,
        mark: Option<Class>,
        name: Option<Token>,
    ) -> Elab<u32> {
        let written = self.written(check, name)?;
        let binding = self.bound(check, value, type_, mark, written)?;
        Ok(self.entered(check, written, binding))
    }

    /// A statement that binds a value written back to a name of the
    /// scope, which it hides from here on: where a branch learns that a
    /// variable is a value and the term cannot say so, the name of the
    /// variable is bound to the value.
    pub(crate) fn bind_in_place_of(
        &mut self,
        check: &mut Ck<'s>,
        value: Value<Unknown>,
        type_: Value<Unknown>,
        written: &'s str,
        mark: Option<Class>,
    ) -> Elab<()> {
        let binding = self.bound(
            check,
            |check| {
                let of = check.written_typed(type_)?;
                let asked = check.as_expected(&of)?;
                Ok(check.written_back(value, asked)?)
            },
            type_,
            mark,
            Some(written),
        )?;
        check.run_mut().enter(Some(written), binding);
        Ok(())
    }

    /// The statement that binds what `value` makes where the statement
    /// stands, of a type, held as a mark says, and the binding the rule
    /// gives it.
    fn bound(
        &mut self,
        check: &mut Ck<'s>,
        value: impl FnOnce(&mut Ck<'s>) -> Elab<Typed<Unknown>>,
        type_: Value<Unknown>,
        mark: Option<Class>,
        written: Option<&'s str>,
    ) -> Elab<Value<Unknown>> {
        self.reserve(check, 1);
        let binding = check.bind_type(Fresh::NEW, mark, false, |check, _| {
            Ok::<_, Stop>(Some(check.written_typed(type_)?))
        })?;
        let value = value(check)?;
        let name = written.map(|written| check.run_mut().writer.name(written));
        Ok(check.bind_value(&mut self.sequence, binding, value, name)?)
    }

    /// The text of a name a pattern binds, refused where the pattern binds
    /// it twice.
    pub(crate) fn written(
        &mut self,
        check: &mut Ck<'s>,
        name: Option<Token>,
    ) -> Elab<Option<&'s str>> {
        let run = check.run_mut();
        let written = name.map(|name| run.statement.token_text(name));
        if let (Some(name), Some(written)) = (name, written) {
            if self.in_statement.contains(&written) {
                return Err(run.error(
                    Code::NameDefinedTwice,
                    at_token(name),
                    Message::new("`{name}` is bound twice by this pattern")
                        .with("name", text(written)),
                ));
            }
            self.in_statement.push(written);
        }
        Ok(written)
    }

    /// Brings into scope a name the rule of a statement bound, whose
    /// binder the rule opened. The answer is the level of the binder, by
    /// which it is mentioned.
    pub(crate) fn entered(
        &mut self,
        check: &mut Ck<'s>,
        written: Option<&'s str>,
        binding: Value<Unknown>,
    ) -> u32 {
        let run = check.run_mut();
        let level = run.scope.len() as u32;
        run.enter(written, binding);
        level
    }

    /// Enters a binding of the sequence that stands for a local handed
    /// on (`loops.rs`, `Handed`).
    pub(crate) fn entered_standing_for(
        &mut self,
        check: &mut Ck<'s>,
        written: Option<&'s str>,
        binding: Value<Unknown>,
        origin: luminus_kernel::Local<Unknown>,
    ) {
        check
            .run_mut()
            .enter_standing_for(written, binding, None, origin);
    }

    /// The sequence of the statements over a result, and the scope as it
    /// was at `depth`.
    pub(crate) fn finish(
        self,
        check: &mut Ck<'s>,
        depth: usize,
        result: Typed<Unknown>,
    ) -> Elab<Typed<Unknown>> {
        // A part bound in front was counted as bound for the statement
        // it stood in. The statement that names it is of this sequence,
        // which the rules read as they read any statement whose value
        // is a new one: what holds a new value gives one, and what
        // leans on a member not decided yet leans on it too.
        let mut holds = self.holds;
        let run = check.run_mut();
        run.sequences_ended[self.serial as usize] = true;
        let serial = self.serial;
        run.logs.held_late.retain(|(of, verdict, members)| {
            if *of == serial {
                holds.join(*verdict, members);
            }
            *of != serial
        });
        // A statement reserved in it whose part is not walked yet is a
        // call whose verdict is not known: the sequence leans on it.
        for &(of, unknown) in &run.reservations_open {
            if of == serial {
                holds.join(
                    luminus_kernel::Verdict::Undecided,
                    &[luminus_kernel::Leaned::Reserved(unknown)],
                );
            }
        }
        check.gives(&holds);
        let took = self.sequence.took();
        let ended = check.sequence_ends(Fresh::NEW, self.sequence, result);
        // What a statement that took a value apart learned held to here.
        if took {
            crate::elaboration::sync_refinement(check);
        }
        check.run_mut().leave(depth);
        Ok(ended?)
    }

    /// Starts a new statement: a name may be bound once in each.
    pub(crate) fn new_statement(&mut self) {
        self.in_statement.clear();
    }
}

/// A block: its statements in a loop, each by the rule of a statement of
/// a sequence, then its value, against the type expected where there is
/// one. O(1) for each statement beside its walk, and no nesting for their
/// number.
fn block<'s>(
    check: &mut Ck<'s>,
    node: Node,
    items: Children<'s>,
    has_value: bool,
    expected: Option<Expected<Unknown>>,
) -> Elab<Typed<Unknown>> {
    let mut items: Vec<Node> = items.collect();
    let mut value = if has_value { items.pop() } else { None };
    // A jump that ends a block as its last statement ends it as its
    // value would (`language/values.md`, `loop`).
    if value.is_none()
        && let Some(&last) = items.last()
        && let StatementForm::Expression(jump) = check.run().statement.statement(last)
        && crate::loops::is_jump(check, jump)
    {
        items.pop();
        value = Some(jump);
    }
    block_in(check, node, items, value, expected)
}

/// A block's statements, then its value: where it is an end of a part in
/// work, what that part's end gives (`paths.rs`, `leave`).
fn block_in<'s>(
    check: &mut Ck<'s>,
    node: Node,
    items: Vec<Node>,
    value: Option<Node>,
    expected: Option<Expected<Unknown>>,
) -> Elab<Typed<Unknown>> {
    if items.is_empty() {
        // What the value leaves out is answered by a hypothesis while the
        // scope of the block stands; the rest waits for the statement
        // around the block.
        let since = Since::begin(check);
        let depth = check.run().scope.len();
        let written = leave(check, node, value, Leaves::Block(depth), expected)?;
        crate::unify::settle_hypotheses(check, since)?;
        return Ok(written);
    }
    let run = check.run();
    let depth = run.scope.len();
    // A name the block binds to a module is bound to the end of the
    // block.
    let aliases = run.aliases;
    // The block is a front: a part of a statement, or of its value, that
    // gives a new value is bound in it.
    let writing = Writing::new(check, items.len(), expected);
    check.run_mut().context.push(Front::Writing(writing));
    let mut walked = Ok(());
    // The statements and the value, which a later statement may take the
    // address of a local in.
    let mut statements = items.clone();
    statements.extend(value);
    for (place, item) in items.into_iter().enumerate() {
        // A local the statement binds whose address is taken after it.
        let source = check.run().statement;
        let bound = match source.statement(item) {
            StatementForm::Definition { name, .. } => Some(name),
            StatementForm::Binding { pattern, .. } => match source.pattern(pattern) {
                Pattern::Name(name) => Some(name),
                _ => None,
            },
            _ => None,
        };
        if bound.is_some_and(|name| {
            crate::cells::address_taken(check, source.token_text(name), &statements[place + 1..])
        }) {
            check.run_mut().address_taken.insert(item);
        }
        let begun = check.statement_depth();
        if let Some(Front::Writing(writing)) =
            check.run_mut().context.last_mut::<crate::front::Front>()
        {
            writing.statement = begun;
        }
        let since = Since::begin(check);
        let thawed = check.run().logs.thawed.len();
        walked = statement(check, item)
            .and_then(|()| settle_statement(check, since))
            .and_then(|()| crate::tokens::refrozen(check, thawed))
            .map_err(|stop| blame(check, stop, at_node(item)));
        if walked.is_err() {
            break;
        }
    }
    // A statement that takes a value apart with other branches gave the
    // block the type those branches have.
    let expected = match check.run().context.last::<crate::front::Front>() {
        Some(Front::Writing(writing)) => writing.sequence.expected(),
        _ => None,
    };
    // The block's value leaves it, and the cells it bound end on the way
    // (`paths.rs`).
    let walked = walked.and_then(|()| {
        let since = Since::begin(check);
        let written = leave(check, node, value, Leaves::Block(depth), expected)?;
        crate::unify::settle_hypotheses(check, since)?;
        Ok(written)
    });
    check.run_mut().aliases = aliases;
    let Front::Writing(writing) = check.run_mut().context.pop::<Front>() else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    writing.finish(check, depth, walked?)
}

/// The sequence of the block in work, taken to add a statement to it.
fn writing<'s>(check: &mut Ck<'s>) -> Elab<Writing<'s>> {
    front::take(check).ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// The term and the type of what a block ends in (`language/syntax.md`,
/// Blocks). A block with no value is, where a type is expected, the
/// value of that type with every entry left out: the tuple, or the one
/// constructor of a `type`, each field found as a binder left out is.
/// Where nothing is expected it is the value of `Unit`. A value given
/// where the `Unit` of a function with no `->` is expected, and that is
/// no `Unit`, is LUS2027.
pub(crate) fn block_value(
    check: &mut Ck<'_>,
    node: Node,
    value: Option<Node>,
    expected: Option<Expected<Unknown>>,
) -> Elab<Typed<Unknown>> {
    match (value, expected) {
        (Some(value), Some(expected)) => {
            let statement = check.run().statement;
            let takes_its_type = matches!(
                statement.expression(value),
                Expression::Constructor { .. }
                    | Expression::UnnamedConstructor { .. }
                    | Expression::Hole
                    // A block and a `match` hand the type on to what
                    // they end in, which is asked there.
                    | Expression::Block { .. }
                    | Expression::Match { .. }
            );
            if !takes_its_type && matches!(check.is_the_unit(expected.type_()), Ok(true)) {
                let typed = infer(check, value)?;
                if !matches!(check.is_the_unit(typed.type_()), Ok(true) | Err(_)) {
                    return Err(check.run_mut().error(
                        Code::BlockHasValue,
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
            let weak = check.weak_head(expected.type_())?;
            match check.shape(weak)? {
                // A body that ends with no value leaves every field of a
                // result tuple out.
                (Shape::TupleType, _) => tuple(check, node, std::iter::empty(), expected),
                (Shape::Rigid(..), _) => construct(check, node, expected, Which::Only, None),
                (Shape::Unknown { .. }, _) => {
                    let typed = unit(check, node)?;
                    checked(check, node, typed, expected)
                }
                _ => Err(no_value(check, node)),
            }
        }
    }
}

/// The error of a block with no value where the type expected has no
/// value with every entry left out.
fn no_value(check: &mut Ck<'_>, node: Node) -> Stop {
    check
        .run_mut()
        .error(Code::BlockHasNoValue, at_node(node), Message::new(""))
}

/// The prelude's `Unit` as a type, typed by the rule of a mention.
pub(crate) fn unit_typed(check: &mut Ck<'_>, node: Node) -> Elab<Typed<Unknown>> {
    match known_name(check, Name::Unit)? {
        Some(unit) => Ok(unit),
        None => Err(check.run_mut().error(
            Code::UnknownName,
            at_node(node),
            Message::new(
                "a function with no `->` and a block with no value give a `Unit`, which this run does not have: give the root `std` with its prelude",
            ),
        )),
    }
}

/// The value of `Unit` and its type: what a block with no value is where
/// nothing is expected of it.
fn unit(check: &mut Ck<'_>, node: Node) -> Elab<Typed<Unknown>> {
    let type_ = unit_typed(check, node)?;
    let expected = check.as_expected(&type_)?;
    construct(check, node, expected, Which::Only, None)
}

/// One statement of a block.
/// Whether a value a block binds by name is a member of its own: a
/// `type`, or a function with a key where code runs (`local.rs`).
fn member_of_its_own(check: &Ck<'_>, value: Node) -> bool {
    let statement = check.run().statement;
    let form = match marking(statement, value) {
        Marking::Type(_, operand) => operand,
        _ => value,
    };
    if matches!(statement.expression(form), Expression::Type { .. }) {
        return check.run().context.any::<crate::front::Front>();
    }
    crate::local::has_key(check, value)
        && !matches!(
            check.standing(),
            luminus_kernel::Standing::Erased | luminus_kernel::Standing::Constant { .. }
        )
        && check.run().context.any::<crate::front::Front>()
}

/// A member a block binds by name (`member_of_its_own`).
fn member_in_block(check: &mut Ck<'_>, name: Token, value: Node) -> Elab<()> {
    let statement = check.run().statement;
    let (class, form) = match marking(statement, value) {
        Marking::Type(class, operand) => (Some(class), operand),
        _ => (None, value),
    };
    match statement.expression(form) {
        Expression::Type { .. } => crate::local::type_(check, name, class, form),
        _ => crate::local::function(check, name, value),
    }
}

/// A local just bound that has an address (`cells.rs`): its `.pointer`
/// or an index of it is taken after it in its block, or its type holds an
/// array, where it holds a value in the program. It is then a cell in the
/// frame, which its name stands for from here on.
fn addressed<'s>(check: &mut Ck<'s>, item: Node, name: Token, binding: Value<Unknown>) -> Elab<()> {
    let taken = check.run_mut().address_taken.remove(&item);
    let Value::Local(local) = binding else {
        return Ok(());
    };
    // A local bound where nothing runs, or a constant, has no cell.
    if !check.bound_where_counted(local) || check.is_constant(local) {
        return Ok(());
    }
    let type_ = check.local_type(local);
    if !taken && !crate::cells::holds_array(check, type_)? {
        return Ok(());
    }
    let class = check.class_of(type_)?;
    if class.in_program != luminus_kernel::Answer::Yes {
        return Ok(());
    }
    crate::cells::bind(check, item, name, local)
}

fn statement<'s>(check: &mut Ck<'s>, item: Node) -> Elab<()> {
    let source = check.run().statement;
    if module_bound(check, item)? {
        return Ok(());
    }
    match source.statement(item) {
        // A function with a key a block binds by name is a member of its
        // own where code runs (`local.rs`).
        StatementForm::Definition {
            name,
            declared_type: None,
            value,
            ..
        } if member_of_its_own(check, value) => crate::local::function(check, name, value),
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
                Pattern::Name(name) if others.is_empty() && member_of_its_own(check, value) => {
                    member_in_block(check, name, value)
                }
                Pattern::Name(name) if others.is_empty() => {
                    let (_, binding) = bind(check, Some(name), None, value)?;
                    addressed(check, item, name, binding)
                }
                Pattern::Hole if others.is_empty() => bind(check, None, None, value).map(|_| ()),
                _ => {
                    let subject = check.subject();
                    // A tuple pattern on an operator names its result
                    // and its equation.
                    let typed = match (source.pattern(pattern), source.expression(value)) {
                        (Pattern::Tuple { .. }, Expression::Operation { operands, .. }) => {
                            stand_at(check, at_node(value));

                            crate::operators::operation(
                                check,
                                value,
                                operands,
                                None,
                                crate::operators::Read::Whole,
                            )
                            .map_err(|stop| blame(check, stop, at_node(value)))?
                        }
                        // And so on the function of an operation.
                        (Pattern::Tuple { .. }, Expression::Operand { primary, postfixes }) => {
                            let whole = crate::operators::Read::Whole;
                            operand(check, value, primary, postfixes, whole)?
                        }
                        _ => infer(check, value)?,
                    };
                    // A value a pattern opens has a name.
                    let began = subject.began();
                    let typed = named(check, value, &began, typed)?;
                    let typed = with_its_type(check, typed, &began)?;
                    let type_ = typed.type_();
                    let mut writing = writing(check)?;
                    writing.new_statement();
                    // The other branches give the value of the block, and
                    // a proof is taken apart for what the block gives.
                    let of_proof = matches!(check.is_proposition(type_), Ok(true));
                    let typed_block = match others.is_empty() && !of_proof {
                        true => Ok(()),
                        false => block_type(check, &mut writing),
                    };
                    if let Err(stop) = typed_block {
                        front::put(check, writing);
                        return Err(stop);
                    }
                    let written = value;
                    let value = check.value(&typed)?;
                    let bound = crate::rows::bind_rows(
                        check,
                        &mut writing,
                        item,
                        written,
                        pattern,
                        &others,
                        (typed, value),
                        subject,
                    );
                    front::put(check, writing);
                    bound
                }
            }
        }
        StatementForm::Write { name, steps, value } => {
            crate::loops::write(check, item, name, steps, value)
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
fn module_bound<'s>(check: &mut Ck<'s>, item: Node) -> Elab<bool> {
    let source = check.run().statement;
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
            Pattern::Name(name) => (Err(name), value),
            Pattern::Tuple { fields } => (Ok(fields), value),
            _ => return Ok(false),
        },
        _ => return Ok(false),
    };
    let Some(stands) = crate::resolve::stands_for(check, value)? else {
        return Ok(false);
    };
    let run = check.run_mut();
    match (pattern, stands) {
        (Err(name), stands) => run.bind_alias(source.token_text(name), stands),
        (Ok(fields), Stands::Module(module)) => {
            for entry in fields {
                let entry = source.entry(entry);
                let Pattern::Name(bound) = source.pattern(entry.value) else {
                    return Err(run.error(
                        Code::StatementNotAllowedHere,
                        at_node(entry.value),
                        Message::new(
                            "an entry of a pattern on a module is `name` or `name = other`",
                        ),
                    ));
                };
                let field = entry.name.unwrap_or(bound);
                match run.field(module, source.token_text(field)) {
                    (crate::names::Found::Public, Some(stands)) => {
                        run.bind_alias(source.token_text(bound), stands);
                    }
                    (found, _) => {
                        return Err(crate::resolve::no_field(run, module, field, found));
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
enum Declared {
    /// As the source writes it.
    Written(Node),
    /// The type of the local a write hides, and whether that local is a
    /// constant, which the write keeps.
    Of(Value<Unknown>, bool),
}

/// A statement of the block in work that binds a value the source writes
/// to no name, of a type: the value of an exit of a loop, which runs as a
/// statement does whatever its type (`loops.rs`, `exit`). The answer is
/// the name.
pub(crate) fn bind_unnamed(
    check: &mut Ck<'_>,
    value: Node,
    type_: Option<Value<Unknown>>,
) -> Elab<Value<Unknown>> {
    let begun = check.statement_depth();
    if let Some(Front::Writing(writing)) = check.run_mut().context.last_mut::<crate::front::Front>()
    {
        writing.statement = begun;
    }
    let declared = type_.map(|type_| Declared::Of(type_, false));
    bind(check, None, declared, value).map(|(_, binding)| binding)
}

/// The statement of a write, `mutable name = value;`: a new local of the
/// name, of the type of the local it hides (`loops.rs`, `write`).
pub(crate) fn bind_written(
    check: &mut Ck<'_>,
    name: Token,
    (type_, constant): (Value<Unknown>, bool),
    value: Node,
) -> Elab<()> {
    bind(
        check,
        Some(name),
        Some(Declared::Of(type_, constant)),
        value,
    )
    .map(|_| ())
}

/// What gives the value of a statement the checker writes, in place of
/// the walk of its node.
pub(crate) type Walk<'a, 's> = &'a mut dyn FnMut(&mut Ck<'s>) -> Elab<Typed<Unknown>>;

fn bind<'s>(
    check: &mut Ck<'s>,
    name: Option<Token>,
    declared: Option<Declared>,
    value: Node,
) -> Elab<(u32, Value<Unknown>)> {
    bind_with(check, name, declared, value, None)
}

/// A statement that binds a value with no name, which `walk` gives: a
/// part the checker writes where the source writes another form, as a
/// write of a cell (`loops.rs`, `write`). `node` is where it is blamed.
pub(crate) fn bind_walked<'s>(check: &mut Ck<'s>, node: Node, walk: Walk<'_, 's>) -> Elab<()> {
    bind_with(check, None, None, node, Some(walk)).map(|_| ())
}

/// As `bind_walked`, and the value of the binding.
pub(crate) fn bind_walked_value<'s>(
    check: &mut Ck<'s>,
    node: Node,
    walk: Walk<'_, 's>,
) -> Elab<Value<Unknown>> {
    bind_with(check, None, None, node, Some(walk)).map(|(_, binding)| binding)
}

/// A statement of the block in work that opens a local of a record or a
/// tuple into a name for each field, as `names` writes them, a field with
/// none written given none: the locals.
pub(crate) fn opened_statement<'s>(
    check: &mut Ck<'s>,
    whole: luminus_kernel::Local<Unknown>,
    names: &[Option<&'s str>],
) -> Elab<Vec<luminus_kernel::Local<Unknown>>> {
    let count = names.len();
    let interned: Vec<Option<luminus_terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.run_mut().writer.name(name)))
        .collect();
    let mut writing = writing(check)?;
    writing.new_statement();
    writing.reserve(check, count);
    let mut bindings = Vec::with_capacity(count);
    let opened = (|| {
        let subject = check.subject();
        let part = check.variable(Fresh::NEW, whole)?;
        check.open_statement(
            &mut writing.sequence,
            part,
            &subject,
            count,
            |_, field, binding| {
                bindings.push(binding);
                interned[field]
            },
        )?;
        Ok::<_, Stop>(())
    })();
    let mut locals = Vec::with_capacity(count);
    for (binding, name) in bindings.into_iter().zip(names) {
        writing.entered(check, *name, binding);
        if let Value::Local(local) = binding {
            locals.push(local);
        }
    }
    front::put(check, writing);
    opened?;
    Ok(locals)
}

fn bind_with<'s>(
    check: &mut Ck<'s>,
    name: Option<Token>,
    declared: Option<Declared>,
    value: Node,
    walk: Option<Walk<'_, 's>>,
) -> Elab<(u32, Value<Unknown>)> {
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
    let (constant, value) = match marking(check.run().statement, value) {
        Marking::Constant(operand) => (true, operand),
        _ => (constant, value),
    };
    // Where nothing runs, `constant` changes nothing.
    let constant = constant
        && !matches!(
            check.standing(),
            Standing::Erased | Standing::Constant { .. }
        );
    // The declared type is filled as at the end of a statement before
    // the value is read against it, as a signature is.
    let since = Since::begin(check);
    let binding = check.bind_type(Fresh::NEW, mark, constant, |check, _| match declared {
        Some(Declared::Written(type_node)) => Ok::<_, Stop>(Some(written_type(check, type_node)?)),
        Some(Declared::Of(type_, _)) => Ok(Some(check.written_typed(type_)?)),
        None => Ok(None),
    })?;
    settle_statement(check, since)?;
    let run = check.run_mut();
    run.statements_made += 1;
    run.context
        .push(crate::context::OpenStatement(run.statements_made));
    // A part that jumps out of itself, with the rest of its sequence
    // after it, is the entry of a label in front of the statement.
    let typed = match binding.expected() {
        _ if let Some(walk) = walk => walk(check),
        _ if crate::loops::jumps_out(check, value) => {
            crate::loops::label(check, value, binding.expected())
        }
        // A part that jumps out of itself inside an expression would run
        // before the parts written before it: it is named first.
        _ if crate::loops::calls_a_loop(check, value)
            && crate::loops::holds_a_part(check, value) =>
        {
            Err(check.run_mut().error(
                Code::JumpInsideExpression,
                at_node(value),
                Message::new(
                    "this expression holds a block, `match` or `loop` that jumps out of itself: name that part as a local in a statement of its own before this one",
                ),
            ))
        }
        Some(expected) => check_against(check, value, expected),
        None => infer(check, value),
    };
    check
        .run_mut()
        .context
        .pop::<crate::context::OpenStatement>();
    let typed = typed?;
    // The name is blamed where it is written.
    stand_at(check, name.map_or(at_node(value), at_token));
    let mut writing = writing(check)?;
    writing.in_statement.clear();
    writing.reserve(check, 1);
    let named = writing.written(check, name).and_then(|written| {
        let name = written.map(|written| check.run_mut().writer.name(written));
        let binding = check.bind_value(&mut writing.sequence, binding, typed, name)?;
        Ok((writing.entered(check, written, binding), binding))
    });
    front::put(check, writing);
    let (level, binding) = named?;
    front::decided_late(check, binding)?;
    Ok((level, binding))
}

/// Gives the block in work a type, which the other branches of a
/// statement that takes a value apart give: the type expected of the
/// block, or one left to be found.
fn block_type(check: &mut Ck<'_>, writing: &mut Writing<'_>) -> Elab<()> {
    check.sequence_type(&mut writing.sequence)?;
    Ok(())
}

/// What is told the type of a function before its body is read.
pub(crate) type Declare<'a, 's> = &'a mut dyn FnMut(&mut Ck<'s>, &Typed<Unknown>) -> Elab<()>;

/// What a function written with its signature meets before its body is
/// read. The signature is the declared type of the function: compared
/// with the type expected of it, and then what it leaves open is filled
/// as at the end of a statement, before the body reads it. A join point
/// of the body takes its types, and a call of it asks their class.
pub(crate) enum Before<'a, 's> {
    /// Nothing is known of its type but what it writes.
    Nothing,
    /// The type expected of the function.
    Expected(Value<Unknown>),
    /// The member it is the whole value of, told its type, which ends
    /// the walk of the signature itself (`definition.rs`).
    Declare(Declare<'a, 's>),
}

/// What a `function` of the source gives.
pub(crate) struct Written {
    /// The function, or the function type where it has no body.
    pub(crate) typed: Typed<Unknown>,
    pub(crate) type_: Value<Unknown>,
    /// The type its signature writes, where it has a body.
    pub(crate) signature: Option<Typed<Unknown>>,
}

/// A `function` with its binders and its result written: a function type
/// where it has no body, and otherwise a function, whose type is the one
/// its binders and its result write, read before the body (`Before`).
pub(crate) fn function<'s>(
    check: &mut Ck<'s>,
    node: Node,
    kind: Option<Kind>,
    before: Before<'_, 's>,
) -> Elab<Written> {
    function_with(check, node, kind, before, Vec::new())
}

/// A function written in a body that is a member of its own, whose
/// first binders stand for the locals it closes over (`local.rs`).
pub(crate) fn function_over(check: &mut Ck<'_>, node: Node, closed: Vec<Item>) -> Elab<Written> {
    function_with(check, node, None, Before::Nothing, closed)
}

fn function_with<'s>(
    check: &mut Ck<'s>,
    node: Node,
    kind: Option<Kind>,
    before: Before<'_, 's>,
    closed: Vec<Item>,
) -> Elab<Written> {
    let statement = check.run().statement;
    let Expression::Function {
        name: label,
        binders,
        result,
        body,
    } = statement.expression(node)
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    // A result written `constant U` makes a function the checker runs,
    // of result `U` (`language/values.md`, Functions the checker runs).
    let (result, checked) = match result {
        Some(result) => match marking(statement, result) {
            Marking::Constant(operand) => (Some(operand), true),
            _ => (Some(result), false),
        },
        None => (None, false),
    };
    if checked && kind.is_some_and(|kind| kind != Kind::Checked) {
        return Err(check.run_mut().error(
            Code::MarkDoesNotFit,
            at_node(node),
            Message::new(
                "a function the checker runs, of a result `constant U`, states no other kind",
            ),
        ));
    }
    // A function with no `->` states that it runs.
    let stated = match checked {
        true => Some(Kind::Checked),
        false => kind.or(result.is_none().then_some(Kind::Runs)),
    };
    let binders: Vec<Node> = binders.collect();
    let mut binders_of = closed;
    binders_of.extend(of_signature(check, &binders));
    let binders = binders_of;
    let since = Since::begin(check);
    let (signature, _) = binders_to(check, stated, false, &binders, |check| match result {
        Some(result) => {
            // A result that is no tuple has no field to add.
            let mut holes = Vec::new();
            if !matches!(statement.expression(result), Expression::TupleType { .. }) {
                argument_holes(statement, result, &mut holes);
            }
            if let Some(&hole) = holes.first() {
                return Err(check.run_mut().error(
                        Code::CannotInfer,
                        at_node(hole),
                        Message::new(
                            "a result that is no tuple has no field to add for this `_`: write the result as a tuple type, or the argument",
                        ),
                    ));
            }
            written_type(check, result)
        }
        // A function with no `->` gives a `Unit`.
        None => unit_typed(check, node),
    })?;
    let type_ = check.value(&signature)?;
    warn_defaults(check, &binders, type_);
    let Some(body) = body else {
        let type_ = signature.type_();
        return Ok(Written {
            typed: signature,
            type_,
            signature: None,
        });
    };
    let depth = check.run().scope.len();
    // `self` inside a function written in a body is no name of the
    // definition around it, and names it again once the function ends.
    let outer_self = check.run().of_statement.self_value;
    let declare_none = !matches!(before, Before::Declare(_));
    match before {
        Before::Declare(declare) => declare(check, &signature)?,
        Before::Expected(expected) => {
            compared_ahead(check, type_, expected)?;
            settle_statement(check, since)?;
        }
        Before::Nothing => settle_statement(check, since)?,
    }
    if declare_none && check.run().of_statement.self_function != Some(node) {
        check.run_mut().of_statement.self_value = None;
    }
    // A function written in a body that calls itself, by `self` or by
    // its label, is a function whose body is a join point called with
    // its binders (`loops.rs`, `local_recursion`).
    let recursive = declare_none
        && check.run().of_statement.self_function != Some(node)
        && crate::loops::calls_itself(check, label, Some(body));
    let names: Vec<Option<&'s str>> = binders
        .iter()
        .map(|item| match item {
            Item::Binder(binder) => match statement.binder(*binder) {
                BinderForm::Binder { name, .. } => Some(statement.token_text(name)),
                _ => None,
            },
            Item::Hole(_) => None,
            Item::Closed(index, _) => Some(check.run().closed[*index as usize].name),
        })
        .collect();
    // The function is of the kind of the type its signature writes.
    let function = check.function_of(
        Fresh::NEW,
        &signature,
        binders.len(),
        |check, position, local, mark| {
            check.run_mut().enter_marked(names[position], local, mark);
            stand_at(check, at_node(binders[position].node()));
        },
        |check, _, result| {
            // Its binders are the entries of the scope from `depth` on.
            let locals: Vec<Value<Unknown>> = check.run().scope[depth..]
                .iter()
                .map(|entry| entry.local)
                .collect();
            front::body(check, result, |check| match recursive {
                true => crate::loops::local_recursion(
                    check,
                    node,
                    label.map(|label| statement.token_text(label)),
                    (type_, &names, &locals),
                    body,
                    result,
                ),
                false => crate::loops::body(check, body, result),
            })
        },
    );
    check.run_mut().leave(depth);
    if declare_none {
        check.run_mut().of_statement.self_value = outer_self;
    }
    Ok(Written {
        typed: function?,
        type_,
        signature: Some(signature),
    })
}

/// Compares the type a function's signature writes with the type
/// expected of the function, before its body is read, so that what the
/// expected type fixes is filled by it and not by a later stage. Where
/// the two differ nothing is kept: the rule of the function, once its
/// body is read, says so.
fn compared_ahead(
    check: &mut Ck<'_>,
    written: Value<Unknown>,
    expected: Value<Unknown>,
) -> Elab<()> {
    let trial = crate::elaboration::attempt(check);
    match crate::unify::fits_or_waits(check, written, expected) {
        Ok(()) => {
            crate::elaboration::keep(check, trial);
            crate::unify::drain(check)
        }
        Err(_) => {
            crate::elaboration::give_up(check, trial);
            Ok(())
        }
    }
}

/// A lambda: the rule of a function against the type expected, which
/// gives the types of its binders. Its list is by position: it lists the
/// binders its type writes, and binds an implicit one by name; a binder it
/// does not list is in scope with no name
/// (`language/syntax.md`, Lambdas).
fn lambda<'s>(
    check: &mut Ck<'s>,
    node: Node,
    parameters: Children<'s>,
    body: Node,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let statement = check.run().statement;
    let telescope = check
        .telescope(expected.type_())
        .map_err(|refusal| match refusal {
            Refusal::Wrong(luminus_kernel::Wrong::NotAFunction) => {
                luminus_kernel::Wrong::FunctionUnexpected.into()
            }
            other => Stop::Refusal(other),
        })?;
    let mut signs = check.signature(&telescope)?;
    signs.drain(..telescope.given() as usize);
    let patterns = read_entries(
        check,
        node,
        parameters,
        &signs,
        Callee::Erased,
        Entries::Patterns,
        false,
    )?;
    let mut names = Vec::with_capacity(signs.len());
    for (pattern, sign) in patterns.iter().zip(&signs) {
        names.push(match pattern.map(|pattern| statement.pattern(pattern)) {
            Some(Pattern::Name(name)) => Some(statement.token_text(name)),
            Some(Pattern::Hole) => None,
            None if sign.asked != Asked::Written => None,
            None => {
                return Err(check.run_mut().error(
                    Code::WrongNumberOfArguments,
                    at_node(node),
                    Message::new("the lambda does not list the binder `{name}` of its type")
                        .with("name", text(sign.name.as_deref().unwrap_or(""))),
                ));
            }
            // A pattern takes the binder apart at the head of the body:
            // the binder itself has no name.
            Some(_) => None,
        });
    }
    let depth = check.run().scope.len();
    // A binder a pattern takes apart: its pattern, where it is more than
    // a name.
    let opened = |position: usize| {
        patterns[position].filter(|pattern| {
            !matches!(
                statement.pattern(*pattern),
                Pattern::Name(_) | Pattern::Hole
            )
        })
    };
    // A lambda states no kind: it takes that of the type expected.
    let function = check.function(
        Fresh::NEW,
        expected,
        None,
        names.len(),
        |check, position, _, _| {
            let name = names[position].map(|name| check.run_mut().writer.name(name));
            Ok::<_, Stop>(Binds::Stated { name })
        },
        |check, position, local, mark| {
            check.run_mut().enter_marked(names[position], local, mark);
            stand_at(check, at_node(patterns[position].unwrap_or(node)));
        },
        |check, _, result| {
            // Each binder is the entry of the scope its position makes.
            let opened: Vec<OpenedBinder> = (0..names.len())
                .filter_map(|position| {
                    opened(position)
                        .map(|pattern| (pattern, check.run().scope[depth + position].local))
                })
                .collect();
            front::body(check, result, |check| {
                // Each pattern is a binding of its binder, in order, in
                // front of the body.
                for (pattern, local) in opened {
                    let subject = check.subject();
                    let Value::Local(binder) = local else {
                        return Err(luminus_kernel::Wrong::Malformed.into());
                    };
                    let typed = check.variable(Fresh::NEW, binder)?;
                    let mut writing = writing(check)?;
                    writing.new_statement();
                    let bound = crate::rows::bind_rows(
                        check,
                        &mut writing,
                        pattern,
                        pattern,
                        pattern,
                        &[],
                        (typed, local),
                        subject,
                    );
                    front::put(check, writing);
                    bound?;
                }
                crate::loops::body(check, body, result)
            })
        },
    );
    check.run_mut().leave(depth);
    function
}

/// Warns of each binder of a function type that writes `= _` and that
/// no call can find (LUS2053), with the fix that takes `= _` off.
fn warn_defaults(check: &mut Ck<'_>, binders: &[Item], type_: Value<Unknown>) {
    // A binder of a trait the table of instances fills is found there.
    let mut table = |check: &mut Ck<'_>, type_| crate::operators::of_the_table(check, type_);
    let Ok(positions) = check.defaults_no_call_finds(type_, &mut table) else {
        return;
    };
    let statement = check.run().statement;
    for position in positions {
        let Some(Item::Binder(binder)) = binders.get(position) else {
            continue;
        };
        let BinderForm::Binder {
            name,
            default: Some(default),
            ..
        } = statement.binder(*binder)
        else {
            continue;
        };
        let hole = statement.first_token(default);
        let Some(equals) = hole.index().checked_sub(1) else {
            continue;
        };
        let run = check.run_mut();
        let place = run.place(at_node(default));
        let equals = run.place(crate::At::Token(luminus_syntax::Token::from_index(equals)));
        let diagnostic = luminus_diagnostics::Diagnostic::new(
            Code::DefaultNoCallCanFind,
            place,
            Message::new(
                "nothing a call writes fixes `{name}`, and nothing answers for its type: a call that leaves it out cannot find it",
            )
            .with("name", text(statement.token_text(name))),
        )
        .with_edit(equals, "")
        .with_edit(place, "");
        run.logs.diagnostics.push(diagnostic);
    }
}

/// A binder of a lambda that a pattern takes apart: the pattern, and the
/// variable of the binder.
type OpenedBinder = (Node, Value<Unknown>);

/// A `match` on a proof of `Equal(a, b)` whose type expected is no
/// proposition, whose one branch refines a variable `b` to `a`, and where
/// nothing else in scope names `b`: it is written as
/// `cast(F(a), F(b), ap(F, a, b, e), branch)`, with `F` the type expected
/// over `b`, so that it computes on the two types
/// (`language/theory.md`, Cast). None for any other `match`. The branch
/// is walked against `F(a)` in the scope as it stands.
///
/// O(the scope) to see that nothing else names the variable, beside the
/// walk of the branch.
fn transport<'s>(
    check: &mut Ck<'s>,
    node: Node,
    rows: &[(Node, Node)],
    (scrutinee_type, scrutinee_value): (Value<Unknown>, Value<Unknown>),
    subject: &Subject,
    asked: Expected<Unknown>,
) -> Elab<Option<Typed<Unknown>>> {
    let expected = asked.type_();
    let statement = check.run().statement;
    let [(pattern, body)] = rows else {
        return Ok(None);
    };
    if !matches!(statement.pattern(*pattern), Pattern::Constructor { .. }) {
        return Ok(None);
    }
    let Some([of, left, right]) = check.equal_sides(scrutinee_type)? else {
        return Ok(None);
    };
    // The cast reads its result where it is written.
    crate::meetings::decided_before(check, node, asked)?;
    if check.waits_on(expected)?.is_some()
        || !matches!(check.class_of(expected), Ok(class) if !class.proposition)
    {
        return Ok(None);
    }
    // The side that is a variable with no value, the other not naming it.
    let mut sides = None;
    for (variable, other) in [(right, left), (left, right)] {
        if let Value::Local(local) = check.force(variable)?
            && check.local_value(local).is_none()
            && !check.names_local(other, local)?
        {
            sides = Some((local, other));
            break;
        }
    }
    let Some((variable, other)) = sides else {
        return Ok(None);
    };
    for entry in 0..check.run().scope.len() {
        let Value::Local(local) = check.run().scope[entry].local else {
            continue;
        };
        if local == variable || Value::Local(local) == scrutinee_value {
            continue;
        }
        let type_ = check.local_type(local);
        if check.names_local(type_, variable)? {
            return Ok(None);
        }
        if let Some(value) = check.local_value(local)
            && check.names_local(value, variable)?
        {
            return Ok(None);
        }
    }
    check.subject_is_proof(subject, scrutinee_type);
    let variable = Value::Local(variable);
    let cast = cast_over(
        check,
        of,
        (other, variable),
        (expected, variable),
        scrutinee_value,
        |check, expected| {
            // The cast is typed with nothing refined, so the branch is
            // walked with the name of the variable bound to the other
            // side: where it names the variable, it names that value.
            let run = check.run();
            let depth = run.scope.len();
            let named = run
                .scope
                .iter()
                .rev()
                .find(|entry| entry.local == variable)
                .and_then(|entry| Some((entry.name?, run.binders[entry.binder as usize].mark)));
            let Some((name, mark)) = named else {
                return check_against(check, *body, expected);
            };
            // The binding is held as the variable is.
            let mut writing = Writing::new(check, 1, Some(expected));
            writing.bind_in_place_of(check, other, of, name, mark)?;
            check.run_mut().context.push(Front::Writing(writing));
            let walked = check_against(check, *body, expected);
            let Front::Writing(writing) = check.run_mut().context.pop::<Front>() else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            writing.finish(check, depth, walked?)
        },
    )?;
    checked(check, node, cast, asked).map(Some)
}

/// Writes `cast(F(from), F(to), ap(F, from, to, proof), value)`, where
/// the family `F` is the type `whole` over each value in it that converts
/// with `leaf`, which is `from` or `to` and is a variable or a value that
/// waits (`language/theory.md`, Cast, Ap). `of` is the type of the two
/// sides, and the proof is of their `Equal`, in either order. `value` is
/// given the type `F(from)` and answers the value cast. The answer is the
/// cast and the type `F(to)` it is of.
fn cast_over<'s>(
    check: &mut Ck<'s>,
    of: Value<Unknown>,
    (from_side, to_side): (Value<Unknown>, Value<Unknown>),
    (whole, leaf): (Value<Unknown>, Value<Unknown>),
    proof: Value<Unknown>,
    value: impl FnOnce(&mut Ck<'s>, Expected<Unknown>) -> Elab<Typed<Unknown>> + Send,
) -> Elab<Typed<Unknown>> {
    // The family stands where nothing is counted, three times: made once,
    // in the type the cast is from, and used again in the two others.
    let family: std::sync::OnceLock<luminus_kernel::Walked<Unknown>> = std::sync::OnceLock::new();
    let again = |check: &mut Ck<'s>| -> Elab<Typed<Unknown>> {
        let family = family.get().ok_or(luminus_kernel::Wrong::Malformed)?;
        Ok(check.again_kept(family)?)
    };
    let applied = |check: &mut Ck<'s>, function: Typed<Unknown>, side: Value<Unknown>| {
        let subject = check.subject();
        check.call(Fresh::NEW, function, &subject, 1, |check, parameter| {
            Ok::<_, Stop>(check.written_back(side, parameter.expected)?)
        })
    };
    check.cast(
        Fresh::NEW,
        |check| {
            let made = family_of(check, of, whole, leaf)?;
            let made = made
                .walked()
                .map_err(|_| luminus_kernel::Wrong::Misplaced)?;
            family
                .set(made)
                .map_err(|_| luminus_kernel::Wrong::Malformed)?;
            let function = again(check)?;
            applied(check, function, from_side)
        },
        |check| {
            let function = again(check)?;
            applied(check, function, to_side)
        },
        |check| {
            check.ap(
                Fresh::NEW,
                |check| again(check),
                |check, asked| Ok::<_, Stop>(check.written_back(from_side, asked)?),
                |check, asked| Ok(check.written_back(to_side, asked)?),
                |check| proved(check, proof),
            )
        },
        value,
    )
}

/// The family a cast is along: a function of a value of `of` to the
/// type `whole` with `leaf` written as that value, typed by the rules of
/// a function type and of a function, and bound with its type.
fn family_of(
    check: &mut Ck<'_>,
    of: Value<Unknown>,
    whole: Value<Unknown>,
    leaf: Value<Unknown>,
) -> Elab<Typed<Unknown>> {
    let began = check.began();
    let depth = check.run().scope.len();
    let family_type = check.function_type(
        Fresh::NEW,
        1,
        Some(Kind::Erased),
        false,
        |check, _, _| {
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(of)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.run_mut().enter(None, local),
        |check, _| sort(check, None),
    );
    check.run_mut().leave(depth);
    let (family_type, _) = family_type?;
    let asked = check.as_expected(&family_type)?;
    let family = check.function(
        Fresh::NEW,
        asked,
        Some(Kind::Erased),
        1,
        |_, _, _, _| Ok::<_, Stop>(Binds::Stated { name: None }),
        |check, _, local, mark| check.run_mut().enter_marked(None, local, mark),
        |check, inside, result| {
            let level = check.run().writer.depth() - 1;
            let over =
                luminus_kernel::quote_abstracting(check, whole, leaf, level).map_err(escaped)?;
            let typed = check.infer(over, inside)?;
            Ok(check.checked(typed, result)??)
        },
    );
    check.run_mut().leave(depth);
    with_its_type(check, family?, &began)
}

/// A proof in scope, by the rule of a variable where it is one, and
/// written back and typed by the rules otherwise.
fn proved(check: &mut Ck<'_>, proof: Value<Unknown>) -> Elab<Typed<Unknown>> {
    match check.force(proof)? {
        Value::Local(local) if check.run().locals.contains_key(&local) => {
            Ok(check.variable(Fresh::NEW, local)?)
        }
        _ => Ok(check.written_typed(proof)?),
    }
}

/// A proof in scope that two values are equal, in either order: the
/// innermost variable whose type is the `Equal` of the two, with that
/// type and the type of the two sides. O(the scope) comparisons.
fn equation_in_scope(
    check: &mut Ck<'_>,
    node: Node,
    one: Value<Unknown>,
    other: Value<Unknown>,
) -> Elab<Option<[Value<Unknown>; 3]>> {
    for entry in (0..check.run().scope.len()).rev() {
        let candidate = check.run().scope[entry].local;
        let Value::Local(local) = candidate else {
            continue;
        };
        let type_ = check.local_type(local);
        let Some([of, left, right]) = check.equal_sides(type_)? else {
            continue;
        };
        for (first, second) in [(left, right), (right, left)] {
            if check.converts_as_it_stands(first, one)?
                && check.converts_as_it_stands(second, other)?
            {
                return Ok(Some([candidate, type_, of]));
            }
        }
    }
    decided_equation(check, node, one, other)
}

/// A decided proof that two values are equal, where one of them waits
/// (`language/proofs.md`, Decided arithmetic and Decided equality): the
/// proof, its type and the type of the two. None where the hypotheses in
/// scope do not decide it, which is no error here.
fn decided_equation(
    check: &mut Ck<'_>,
    node: Node,
    one: Value<Unknown>,
    other: Value<Unknown>,
) -> Elab<Option<[Value<Unknown>; 3]>> {
    let mut of = None;
    for side in [one, other] {
        let forced = check.force(side)?;
        if matches!(forced, Value::Local(_) | Value::Neutral(_)) {
            of = check.type_of_waiting(forced)?;
            break;
        }
    }
    let Some(of) = of else {
        return Ok(None);
    };
    let goal = equal_in_file(check, node, [of, one, other])?;
    let trial = crate::elaboration::attempt(check);
    let made = (|| {
        let typed = check.written_typed(goal)?;
        let expected = check.as_expected(&typed)?;
        let (unknown, hole) = unknown_at(check, expected, at_node(node), Role::Made)?;
        let decided = crate::unify::in_own_scope(check, unknown, |check, own| {
            crate::decided::decided(
                check,
                own,
                goal,
                at_node(node),
                crate::decided::Asked::Quietly,
            )
        })?;
        Ok::<_, Stop>((decided, hole))
    })();
    match made {
        Ok((crate::decided::Decided::Filled, hole)) => {
            crate::elaboration::keep(check, trial);
            let proof = check.value(&hole)?;
            Ok(Some([proof, goal, of]))
        }
        Ok(_) | Err(Stop::Refusal(_)) => {
            crate::elaboration::give_up(check, trial);
            Ok(None)
        }
        Err(stop) => {
            crate::elaboration::give_up(check, trial);
            Err(stop)
        }
    }
}

/// A former applied: the address of its block with its member, which tell
/// two formers apart, and its arguments.
type Applied = ((usize, Member), Vec<Value<Unknown>>);

/// The arguments of a former applied, with what tells two formers apart;
/// none for any other value.
fn applied_former(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<Applied>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(mentioned, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let block = mentioned
        .block
        .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize);
    let values = (0..arguments.count())
        .map(|position| check.argument_at(arguments, position))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some(((block, mentioned.member), values)))
}

/// Where two types are one former at arguments that differ, the paths to
/// the pairs that differ, each with a proof in scope that the two are
/// equal, in reading order. A pair with no proof that is again one former
/// at two runs of arguments is read by its arguments. False where a pair
/// has neither.
fn differing(
    check: &mut Ck<'_>,
    node: Node,
    found: Value<Unknown>,
    expected: Value<Unknown>,
    path: &mut Vec<u32>,
    pairs: &mut Vec<(Vec<u32>, [Value<Unknown>; 3])>,
) -> Elab<bool> {
    if check.converts_as_it_stands(found, expected)? {
        return Ok(true);
    }
    if let Some(proof) = equation_in_scope(check, node, found, expected)? {
        pairs.push((path.clone(), proof));
        return Ok(true);
    }
    let (Some((one, given)), Some((other, asked))) = (
        applied_former(check, found)?,
        applied_former(check, expected)?,
    ) else {
        return Ok(false);
    };
    if one != other || given.len() != asked.len() {
        return Ok(false);
    }
    for (position, (given, asked)) in given.into_iter().zip(asked).enumerate() {
        path.push(position as u32);
        let proved = check.nested(|check| differing(check, node, given, asked, path, pairs))?;
        path.pop();
        if !proved {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The argument of a former applied at a path.
fn argument_on(check: &mut Ck<'_>, type_: Value<Unknown>, path: &[u32]) -> Elab<Value<Unknown>> {
    let mut at = type_;
    for position in path {
        let Some((_, mut arguments)) = applied_former(check, at)? else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        at = arguments.swap_remove(*position as usize);
    }
    Ok(at)
}

/// A value of a type that stands where another type is expected, the two
/// one former at arguments that a proof in scope shows equal: the value
/// cast along each proof in turn, left to right
/// (`language/proofs.md`, Equal types). The family of a cast is the type
/// so far over the argument cast, so it takes every place the argument
/// stands at. None where the two types hold an unknown, are no such
/// pair, a pair has no proof in scope, or neither side of a pair is a
/// variable or a value that waits, which a family is written over.
///
/// O(the arguments) comparisons, each with O(the scope) for its proof.
pub(crate) fn cast_where_equal(
    check: &mut Ck<'_>,
    node: Node,
    typed: Typed<Unknown>,
    expected: Value<Unknown>,
) -> Elab<Result<Typed<Unknown>, Typed<Unknown>>> {
    let found = typed.type_();
    if check.holds_unknown(found)? || check.holds_unknown(expected)? {
        return Ok(Err(typed));
    }
    let mut pairs = Vec::new();
    if !differing(check, node, found, expected, &mut Vec::new(), &mut pairs)? {
        return Ok(Err(typed));
    }
    // Each cast is planned before any is written: a pair that cannot be
    // cast leaves the term as it was.
    let mut casts = Vec::with_capacity(pairs.len());
    let mut current = found;
    for (path, [proof, _, of]) in pairs {
        let from_side = argument_on(check, current, &path)?;
        let to_side = argument_on(check, expected, &path)?;
        // An earlier cast took every place its argument stood at.
        if check.converts_as_it_stands(from_side, to_side)? {
            continue;
        }
        let next = check.replaced(current, &path, to_side)?;
        let waits = |check: &mut Ck<'_>, side| {
            Ok::<_, Stop>(matches!(
                check.force(side)?,
                Value::Local(_) | Value::Neutral(_)
            ))
        };
        let family = if waits(check, from_side)? {
            (current, from_side)
        } else if waits(check, to_side)? {
            (next, to_side)
        } else {
            return Ok(Err(typed));
        };
        casts.push((of, (from_side, to_side), family, proof, current));
        current = next;
    }
    if !check.converts_as_it_stands(current, expected)? {
        return Ok(Err(typed));
    }
    // The value stands in the innermost cast, which stands in the next:
    // a cast stands where its value does, so the value is kept to be
    // taken there.
    Ok(Ok(casts_over(check, node, &casts, typed.kept())?))
}

/// A cast planned by `cast_where_equal`: the type of its sides, the
/// sides, its family, its proof and the type its value has.
type Cast = (
    Value<Unknown>,
    (Value<Unknown>, Value<Unknown>),
    (Value<Unknown>, Value<Unknown>),
    Value<Unknown>,
    Value<Unknown>,
);

/// The casts in turn over a value: the last is outermost, and each
/// takes the one before as its value. Nests once for each cast, which
/// is one for each argument of one former.
fn casts_over(
    check: &mut Ck<'_>,
    node: Node,
    casts: &[Cast],
    value: luminus_kernel::Walked<Unknown>,
) -> Elab<Typed<Unknown>> {
    let Some((&(of, sides, family, proof, has), before)) = casts.split_last() else {
        return Ok(value.part());
    };
    cast_over(check, of, sides, family, proof, |check, from| {
        let inner = check.nested(|check| casts_over(check, node, before, value))?;
        fits(check, has, from.type_(), at_node(node))?;
        checked(check, node, inner, from)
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
    let subject = check.subject();
    let typed = match path {
        Some(field) => check.variable(Fresh::NEW, field)?,
        None => infer(check, scrutinee)?,
    };
    // A scrutinee that gives a new value is bound first.
    let began = subject.began();
    let typed = named(check, scrutinee, &began, typed)?;
    let typed = with_its_type(check, typed, &began)?;
    let value = check.value(&typed)?;
    match_on(
        check,
        node,
        scrutinee,
        branches,
        (typed, value),
        subject,
        expected,
    )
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
/// and its value. Where the type of the scrutinee waits on an unknown, so
/// does the `match`.
pub(crate) fn match_on<'s>(
    check: &mut Ck<'s>,
    node: Node,
    scrutinee: Node,
    branches: Children<'s>,
    (typed, scrutinee_value): (Typed<Unknown>, Value<Unknown>),
    subject: Subject,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let scrutinee_type = typed.type_();
    if let Some(on) = check.waits_on(scrutinee_type)? {
        // Its ends are walked when the walk is taken up, after its
        // statement may have gone on.
        crate::meetings::decided_before(check, node, expected)?;
        let step = Step::Match {
            node,
            scrutinee,
            branches,
            value: (typed, scrutinee_value),
            subject,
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
        crate::meetings::decided_before(check, node, expected)?;
    }
    let sides = (scrutinee_type, scrutinee_value);
    if let Some(cast) = transport(check, node, &rows, sides, &subject, expected)? {
        return Ok(cast);
    }
    let value = (typed, scrutinee_value);
    crate::rows::match_rows(check, node, scrutinee, &rows, value, subject, expected)
}
