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
//! A part that a rule looks at or gives to a binder, and that gives a
//! new value, is bound in front of the statement in work (`front.rs`):
//! the sequence of a block is held by the front while a statement's value
//! is walked, and taken to add the statement once it is. A term written
//! before such a name is bound is raised where it is used
//! (`Elaboration::raised`). A function given whole as a field of a record
//! in the value of a top-level definition is written as a member of the
//! block (`lifted`).
//!
//! The walk says where each node stands (`Check::at`) before the rule
//! that reads it, and announces as a subject what it walks before the
//! rule that takes it: the function of a call, a value a field is read
//! of, a scrutinee, a value a pattern opens. The rules count the uses
//! from that (`luminus_kernel`, `count.rs`), and `usage.rs` writes what
//! they refuse.
//!
//! Time: one visit for each node, each O(1) beside the rule it asks and,
//! where a type is written back, its quote. The walk nests as the source
//! nests, on a stack that grows (`Check::nested`), and not as the
//! statements of a block follow one another.

use luminus_diagnostics::{Code, Message, Value as Named};
use std::cell::Cell;

use luminus_kernel::{Asked, Refusal, Sequence, Shape, Sign, Subject, Taking, Value};
use luminus_syntax::{
    BinderForm, Children, Expression, Mark, Node, Pattern, Postfix, StatementForm, Token,
};
use luminus_terms::{
    Binder, Bound, Class, Default, Form, Kind, Kinded, Member, Name, Read, Target, Term, Unknown,
    Variable,
};

use crate::call::{Callee, Entries, argument, hole, read_entries};
use crate::elaboration::{Ck, Elab, Role, Stop, blame, node as at_node, token as at_token};
use crate::front::{self, Front, named};
use crate::names::{Constructor, Stands};
use crate::quote::{Escape, Target as QuoteTarget, quote, quote_naming};
use crate::resolve::{Resolved, bare, close_in_scope, resolve, untyped};
use crate::unify::{Since, fits, settle_statement};
use crate::walk::{Step, postpone};

pub(crate) fn text(name: &str) -> Named {
    Named::Text(name.to_owned())
}

/// The error of a form the compiler does not read yet.
pub(crate) fn not_read(check: &mut Ck<'_>, node: Node, what: &'static str) -> Stop {
    check.run_mut().error(
        Code::CompilerFault,
        at_node(node),
        Message::new("the compiler does not read {what} yet").with("what", text(what)),
    )
}

pub(crate) fn class_of(mark: Mark) -> Class {
    match mark {
        Mark::Free => Class::Free,
        Mark::Linear => Class::Linear,
        Mark::Ghost => Class::Ghost,
        Mark::Tracked => Class::Tracked,
        Mark::Proposition => Class::Proposition,
    }
}

/// Writes a type as a term of the scope as it is now.
pub(crate) fn write_back(check: &mut Ck<'_>, value: Value<Unknown>) -> Elab<Term> {
    write_back_of(check, value, Value::sort(None))
}

/// Writes a value of a type as a term of the scope as it is now. Where
/// the value holds an unknown that is not written yet, an unknown stands
/// for the term, and is solved to the value once it can be written.
pub(crate) fn write_back_of(
    check: &mut Ck<'_>,
    value: Value<Unknown>,
    type_: Value<Unknown>,
) -> Elab<Term> {
    match quote(check, value, QuoteTarget::Here) {
        Err(Escape::Waits(_)) => {
            let run = check.run_mut();
            let place = run.place(run.standing_at);
            let (_, term) = run.unknown(type_, place, Role::Made);
            let environment = run.environment;
            let written = check.evaluate(term, environment)?;
            fits(check, written, value, place.at)?;
            Ok(term)
        }
        written => written.map_err(escaped),
    }
}

fn escaped(escape: Escape) -> Stop {
    match escape {
        Escape::Waits(unknown) => Stop::Refusal(Refusal::Stuck(unknown)),
        Escape::Wrong(wrong) => wrong.into(),
        Escape::OutOfScope | Escape::Occurs => luminus_kernel::Wrong::Malformed.into(),
    }
}

/// A new unknown of a type, as a term and as its value.
pub(crate) fn unknown<'s>(
    check: &mut Ck<'s>,
    type_: Value<Unknown>,
    node: Node,
) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let place = run.place(at_node(node));
    let (_, term) = run.unknown(type_, place, Role::Made);
    let environment = run.environment;
    Ok((term, check.evaluate(term, environment)?))
}

/// Says where what is walked next stands, for the count of uses.
pub(crate) fn stand_at(check: &mut Ck<'_>, at: crate::names::At) {
    let run = check.run_mut();
    run.standing_at = at;
    let place = run.place(at);
    check.at(Some(place));
}

/// The term of an expression and its type.
pub(crate) fn infer<'s>(check: &mut Ck<'s>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    stand_at(check, at_node(node));
    check
        .nested(|check| infer_form(check, node))
        .map_err(|stop| blame(check, stop, at_node(node)))
}

/// The term of an expression that has the type expected.
pub(crate) fn check_against<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Value<Unknown>,
) -> Elab<Term> {
    stand_at(check, at_node(node));
    check
        .nested(|check| check_form(check, node, expected))
        .map_err(|stop| blame(check, stop, at_node(node)))
}

/// The term of an expression that stands where a type is written, and the
/// type of that term, which its rule asks to be a sort. A `_` there is a
/// type left to be found.
fn written_type(check: &mut Ck<'_>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    if let Expression::Hole = check.run().statement.expression(node) {
        stand_at(check, at_node(node));
        return hole(check, node, Some(Value::sort(None)));
    }
    // A `type` that leaves a value parameter out is the type of some
    // value of it.
    if let Some(some) = crate::some::formed(check, node)? {
        return Ok(some);
    }
    type_form(check, node)
}

/// An expression where a type is written, with the type of its term.
pub(crate) fn type_form(check: &mut Ck<'_>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    // A comparison where a type is written is its proposition.
    if let Expression::Operation {
        level: luminus_syntax::Level::Comparison,
        operands,
    } = check.run().statement.expression(node)
    {
        stand_at(check, at_node(node));
        return check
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
    }
    infer(check, node)
}

fn infer_form<'s>(check: &mut Ck<'s>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    let statement = check.run().statement;
    match statement.expression(node) {
        Expression::Name(name) => mention(check, name),
        Expression::Sort => sort(check, None),
        Expression::Marked {
            mark,
            constant: false,
            operand,
        } => match (mark, statement.expression(operand)) {
            (Some(mark), Expression::Sort) => sort(check, Some(class_of(mark))),
            (mark, Expression::Function { .. }) => {
                function(check, operand, mark, None).map(|written| (written.term, written.type_))
            }
            (Some(_), _) => Err(check.run_mut().error(
                Code::MarkDoesNotFit,
                at_node(node),
                Message::new(
                    "a mark that changes a class stands at the head of the type of a binder or of a field of a result tuple",
                ),
            )),
            _ => Err(not_read(check, node, "`constant` here")),
        },
        Expression::Hole => hole(check, node, None),
        Expression::SelfType => match check.run().self_type {
            Some(former) => own(check, former),
            None => Err(not_read(
                check,
                node,
                "`Self` outside the `type` of a definition",
            )),
        },
        Expression::SelfValue => match check.run().self_value {
            Some(member) => own(check, member),
            None => Err(not_read(
                check,
                node,
                "`self` outside the function of a definition",
            )),
        },
        Expression::Operand { primary, postfixes } => operand(check, node, primary, postfixes),
        Expression::Function { .. } => {
            function(check, node, None, None).map(|written| (written.term, written.type_))
        }
        Expression::Match {
            scrutinee,
            branches,
        } => {
            let (_, motive) = unknown(check, Value::sort(None), node)?;
            let term = match_(check, node, scrutinee, branches, motive)?;
            Ok((term, motive))
        }
        Expression::Block { items, has_value } => block(check, node, items, has_value, None),
        Expression::TupleType { binders } => {
            let binders: Vec<Node> = binders.collect();
            tuple_type(check, &binders)
        }
        Expression::Tuple { entries } => tuple_of_its_fields(check, node, entries),
        Expression::Number(token) => crate::literals::number(check, node, token, None, false),
        Expression::Operation { operands, .. } => {
            crate::operators::operation(check, node, operands, None, crate::operators::Read::Value)
        }
        Expression::Array { item, count } => crate::literals::repeated(check, node, item, count),
        // A list has no type of its own: it waits for the one expected
        // of it.
        Expression::List { .. } => {
            let (_, type_) = unknown(check, Value::sort(None), node)?;
            Ok((check_against(check, node, type_)?, type_))
        }
        Expression::Lambda { .. } => Err(check.run_mut().error(
            Code::CannotInfer,
            at_node(node),
            Message::new("nothing gives the type of this function: write the types of its binders"),
        )),
        Expression::Constructor { .. } | Expression::UnnamedConstructor { .. } => {
            Err(check.run_mut().error(
                Code::ConstructorWithoutType,
                at_node(node),
                Message::new(""),
            ))
        }
        _ => Err(not_read(check, node, "this form")),
    }
}

fn check_form<'s>(check: &mut Ck<'s>, node: Node, expected: Value<Unknown>) -> Elab<Term> {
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
    if takes_its_type && let Some(on) = check.waits_on(expected)? {
        let step = Step::Check { node, expected };
        return Ok(postpone(check, step, Some(expected), on, at_node(node))?.0);
    }
    match statement.expression(node) {
        Expression::Lambda { parameters, body } if lifts(check) => {
            lifted_lambda(check, node, parameters, body, expected)
        }
        Expression::Function { body: Some(_), .. } if lifts(check) => {
            lifted_function(check, node, node, None, expected)
        }
        Expression::Marked {
            mark,
            constant: false,
            operand,
        } if lifts(check)
            && matches!(
                statement.expression(operand),
                Expression::Function { body: Some(_), .. }
            ) =>
        {
            lifted_function(check, node, operand, mark, expected)
        }
        Expression::Lambda { parameters, body } => lambda(check, node, parameters, body, expected),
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
        } => match_(check, node, scrutinee, branches, expected),
        Expression::Hole => Ok(hole(check, node, Some(expected))?.0),
        Expression::Block { items, has_value } => {
            Ok(block(check, node, items, has_value, Some(expected))?.0)
        }
        Expression::Tuple { entries } => tuple(check, node, entries, expected),
        Expression::Number(token) => {
            Ok(crate::literals::number(check, node, token, Some(expected), false)?.0)
        }
        Expression::List { items } => crate::literals::list(check, items, expected),
        Expression::Operation { operands, .. } => Ok(crate::operators::operation(
            check,
            node,
            operands,
            Some(expected),
            crate::operators::Read::Value,
        )?
        .0),
        _ => check_inferred(check, node, expected),
    }
}

/// A form whose type is found, against the type expected: the two fit.
/// Apart from `check_form`, whose frame the walk nests on.
#[inline(never)]
fn check_inferred(check: &mut Ck<'_>, node: Node, expected: Value<Unknown>) -> Elab<Term> {
    let (term, found) = infer(check, node)?;
    let sorts = (check.weak_head(found)?, check.weak_head(expected)?);
    if let (Value::Sort(..), Value::Sort(..)) = sorts {
        // A type belongs to a marked sort by its class.
        stand_at(check, at_node(node));
        check.has_type(found, expected, |check| {
            let environment = check.run().environment;
            Ok::<_, Stop>(check.evaluate(term, environment)?)
        })?;
    } else if let Some(packed) = crate::some::packed(check, node, term, found, expected)? {
        // A value of the full type where some value of the type
        // is expected.
        return Ok(packed);
    } else if let Some(read) = crate::operators::read_as_number(check, node, term, found, expected)?
    {
        // An integer of a fixed type where a number is expected.
        return Ok(read);
    } else if crate::unify::differs(check, found, expected, at_node(node))? {
        // Two types that differ: one former at arguments proved equal
        // is a cast, and any other pair the mismatch.
        return match cast_where_equal(check, node, term, found, expected)? {
            Some(cast) => Ok(cast),
            None => {
                fits(check, found, expected, at_node(node))?;
                Ok(term)
            }
        };
    }
    Ok(term)
}

/// A constructor called on its entries, against the type expected.
#[inline(never)]
fn construct_called(check: &mut Ck<'_>, node: Node, expected: Value<Unknown>) -> Elab<Term> {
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
        _ => Err(not_read(check, node, "what follows this constructor")),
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
    walk: impl FnOnce(&mut Ck<'s>) -> Elab<(Term, Value<Unknown>, Term)>,
) -> Elab<Term> {
    let member = crate::definition::reserve(check, at_node(node));
    check.member_begins(member);
    check.caller_begins(member, true);
    let self_value = check.run_mut().self_value.take();
    let walked = walk(check);
    check.run_mut().self_value = self_value;
    check.caller_ends();
    check.member_ends();
    let run = check.run_mut();
    match walked {
        Ok((type_term, type_, function)) => {
            run.builder.declare_ahead(member, type_term);
            run.lifted.push((member, type_term, function));
            crate::definition::decide_by_type(check, member, type_);
            Ok(check.run_mut().builder.mention(Target::Own(member), None))
        }
        Err(stop) => {
            let nothing = run.builder.tuple_type(&[]);
            run.builder.external(member, nothing);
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
    expected: Value<Unknown>,
) -> Elab<Term> {
    lifted(check, node, |check| {
        let type_term = write_back(check, expected)?;
        let function = lambda(check, node, parameters, body, expected)?;
        Ok((type_term, expected, function))
    })
}

/// A `function` with its binders written, as a member of the block of
/// its own, against the type expected of the field that holds it.
fn lifted_function(
    check: &mut Ck<'_>,
    node: Node,
    function_node: Node,
    mark: Option<Mark>,
    expected: Value<Unknown>,
) -> Elab<Term> {
    lifted(check, node, |check| {
        let written = function(check, function_node, mark, None)?;
        fits(check, written.type_, expected, at_node(node))?;
        let type_term = written.type_term.ok_or(luminus_kernel::Wrong::Malformed)?;
        Ok((type_term, written.type_, written.term))
    })
}

/// A sort written at a new site, with its type: the sort one level up,
/// so that a type written back from it stands at the level it has.
fn sort(check: &mut Ck<'_>, class: Option<Class>) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let site = run.site();
    let term = run.builder.sort(class, site);
    Ok((term, check.type_of_sort(site)?))
}

/// A mention of a member of the block in work.
pub(crate) fn own(check: &mut Ck<'_>, member: Member) -> Elab<(Term, Value<Unknown>)> {
    let target = Target::Own(member);
    let term = check.run_mut().builder.mention(target, None);
    Ok((term, check.mention_type(target, None)?))
}

/// A name that stands alone: a binder in scope, a name of the block in
/// work, a name of the file that an earlier statement brought, or a
/// `public` name of the prelude (`resolve.rs`).
fn mention<'s>(check: &mut Ck<'s>, name: Token) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let written = run.statement.token_text(name);
    let stands = match resolve(run, written, false) {
        Resolved::Local(local, level) => {
            let term = run.builder.at(level);
            let Value::Local(local) = local else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            return Ok((term, check.mention_local(local)));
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
        None => {
            let close = close_in_scope(run, written);
            let message = if close.is_empty() {
                Message::new("no `{name}` is in scope here")
            } else {
                Message::new("no `{name}` is in scope here; close to it: {close}").with(
                    "close",
                    Named::List(close.into_iter().map(Named::Text).collect()),
                )
            };
            Err(run.error(
                Code::UnknownName,
                at_token(name),
                message.with("name", text(written)),
            ))
        }
    }
}

/// A name the rules know, as the checker mentions it for a term it
/// writes itself: the declaration of the file where the file is the
/// prelude, and the prelude's whatever the file binds the name to
/// otherwise. None where the run has no such name.
pub(crate) fn known_name(
    check: &mut Ck<'_>,
    written: &'static str,
) -> Elab<Option<(Term, Value<Unknown>)>> {
    let run = check.run_mut();
    let names = run.names;
    if names.header.knows {
        let now = run.statement_index;
        if let Some(found) = run
            .own
            .get(written)
            .copied()
            .filter(|own| own.statement < now)
        {
            return match found.member {
                Some(member) => own(check, member).map(Some),
                None => Ok(None),
            };
        }
        if let Some(Stands::Member(block, member)) = names
            .entries
            .get(written)
            .filter(|named| named.statement < now)
            .map(|named| &named.stands)
        {
            return crate::resolve::member(check, block, *member).map(Some);
        }
    }
    // The modules of the library always in scope, whatever they export.
    for module in &names.header.bare {
        if !module.knows() {
            continue;
        }
        if let Some(Stands::Member(block, member)) = check.run_mut().known_field(module, written) {
            return crate::resolve::member(check, block, *member).map(Some);
        }
    }
    Ok(None)
}

/// A primary and what follows it: calls, and a constructor after the type
/// that gives it.
fn operand<'s>(
    check: &mut Ck<'s>,
    node: Node,
    primary: Node,
    postfixes: Children<'s>,
) -> Elab<(Term, Value<Unknown>)> {
    let statement = check.run().statement;
    if let Expression::Constructor { .. } = statement.expression(primary) {
        return Err(check.run_mut().error(
            Code::ConstructorWithoutType,
            at_node(node),
            Message::new(""),
        ));
    }
    let mut postfixes: Vec<Postfix<'s>> = postfixes.map(|node| statement.postfix(node)).collect();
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
    let raised = check.raised();
    let (mut term, mut type_) = match reached {
        Some((block, member)) => crate::resolve::member(check, block, member)?,
        None => infer(check, primary)?,
    };
    while let Some(postfix) = postfixes.next() {
        let subject = subjects.pop().expect("one subject for each postfix");
        // What stands before a postfix has a name where it gives a new
        // value.
        term = named(check, node, raised, term, type_)?;
        let (name, entries) = match postfix {
            Postfix::Call(entries) => {
                (term, type_) = call(check, node, term, type_, subject, entries)?;
                continue;
            }
            Postfix::Field(name) if !stands_for_a_type(check, term, type_)? => {
                (term, type_) = project(check, term, type_, subject, name)?;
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
            _ => return Err(not_read(check, node, "this after an operand")),
        };
        // What stands before the dot is the type of the constructor.
        type_ = former_applied(check, primary, term, type_)?;
        term = construct(check, node, type_, Which::Name(name), entries)?;
    }
    Ok((term, type_))
}

/// A term whose type the kernel finds. A function and a tuple are checked
/// against a type and never have theirs found, so where one stands as the
/// value a field is read of, a pattern opens or a `match` looks at, a
/// sequence binds it with its type and gives its name.
fn with_its_type(check: &mut Ck<'_>, term: Term, type_: Value<Unknown>) -> Elab<Term> {
    if !matches!(
        check.run().builder.form(term),
        Form::Function { .. } | Form::Tuple { .. }
    ) {
        return Ok(term);
    }
    let run = check.run();
    let (depth, environment) = (run.scope.len(), run.environment);
    let mut writing = Writing::new(check, 1);
    let level = writing.bind_term(check, term, type_, None)?;
    let name = check.run_mut().builder.at(level);
    Ok(writing.finish(check, depth, environment, name))
}

/// Whether what stands before a dot is a type, so that the dot names a
/// constructor of it: its type is a sort, or it is the former of a `type`.
/// Anything else is a value, and the dot reads a field of it.
fn stands_for_a_type(check: &mut Ck<'_>, term: Term, type_: Value<Unknown>) -> Elab<bool> {
    let weak_type = check.weak_head(type_)?;
    if let (Shape::Sort(..), _) = check.shape(weak_type)? {
        return Ok(true);
    }
    let environment = check.run().environment;
    let value = check.evaluate(term, environment)?;
    let weak = check.weak_head(value)?;
    Ok(match check.shape(weak)? {
        (Shape::Rigid(mentioned, _), _) => matches!(
            match mentioned.block {
                Some(block) => block.declaration(mentioned.member),
                None => check.run().builder.declaration(mentioned.member),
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
    mut term: Term,
    mut type_: Value<Unknown>,
    mut subject: Subject,
    name: Token,
) -> Elab<(Term, Value<Unknown>)> {
    let written = check.run().statement.token_text(name);
    loop {
        if let Some(on) = check.waits_on(type_)? {
            let step = Step::Project {
                term,
                type_,
                subject,
                name,
            };
            return postpone(check, step, None, on, at_token(name));
        }
        let position = field_signs(check, type_)?.and_then(|(_, signs)| {
            signs
                .iter()
                .position(|field| field.name.as_deref() == Some(written))
        });
        let Some(position) = position else {
            // A path goes through some value of a type to the value.
            if let Some(count) = crate::some::fields(check, type_)? {
                term = with_its_type(check, term, type_)?;
                let environment = check.run().environment;
                let value = check.argument(term, environment)?;
                let (inner, _) = check.projection(type_, value, &subject, count as u32 - 1)?;
                term = check.run_mut().builder.projection(term, count as u32 - 1);
                type_ = inner;
                subject = check.subject();
                continue;
            }
            return Err(check.run_mut().error(
                Code::NoSuchField,
                at_token(name),
                Message::new("this value has no field `{name}`").with("name", text(written)),
            ));
        };
        let term = with_its_type(check, term, type_)?;
        let environment = check.run().environment;
        let value = check.argument(term, environment)?;
        let (field_type, _) = check.projection(type_, value, &subject, position as u32)?;
        taken_out(check, type_, field_type, name)?;
        let projected = check.run_mut().builder.projection(term, position as u32);
        return Ok((projected, field_type));
    }
}

/// Refuses a field path that takes a value used once out of a value
/// whose constructor its module does not export (LUS4022): the module
/// alone opens its resources. A field that is copied is read through
/// any constructor. A field whose class is not known, as one of a type
/// parameter, is refused with those used once.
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
    Err(check.run_mut().error(
        Code::TokensOpenedOutsideModule,
        at_token(name),
        Message::new(
            "this field is used once, and `{module}` does not export the constructor that \
             holds it: call a function of the module",
        )
        .with("module", text(module.name())),
    ))
}

/// The rule of a call, over the entries of the source. Where the type of
/// the function waits on an unknown, so does the call.
pub(crate) fn call<'s>(
    check: &mut Ck<'s>,
    node: Node,
    function: Term,
    function_type: Value<Unknown>,
    subject: Subject,
    entries: Children<'s>,
) -> Elab<(Term, Value<Unknown>)> {
    if let Some(on) = check.waits_on(function_type)? {
        let step = Step::Call {
            node,
            function,
            function_type,
            subject,
            entries,
        };
        return postpone(check, step, None, on, at_node(node));
    }
    // Whether the arguments are counted is the kind of the callee: a
    // call through a function type whose kind is not found yet waits
    // for it.
    if let Some(on) = check.kind_waits(function_type)? {
        let step = Step::Call {
            node,
            function,
            function_type,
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
        Kind::Runs | Kind::Tracked => Callee::Counted,
    };
    let filled = read_entries(check, node, entries, &signs, callee, Entries::Values, false)?;
    let written = check.run().written_terms.len();
    let depth = check.run().builder.depth();
    let environment = check.run().environment;
    let called = check.argument(function, environment)?;
    stand_at(check, at_node(node));
    let result = check.call(
        called,
        function_type,
        &subject,
        signs.len(),
        |check, parameter| {
            let position = parameter.position;
            argument(check, node, filled[position], parameter, &signs[position])
        },
    )?;
    let run = check.run_mut();
    let terms = run.take_terms(written);
    let function = run.raised(function, depth);
    Ok((run.builder.application(function, &terms), result))
}

/// A term the checker wrote, of a type found, where a type is
/// expected: the two fit, and a type belongs to a marked sort by its
/// class.
pub(crate) fn has(
    check: &mut Ck<'_>,
    node: Node,
    term: Term,
    found: Value<Unknown>,
    expected: Value<Unknown>,
) -> Elab<()> {
    let sorts = (check.weak_head(found)?, check.weak_head(expected)?);
    if let (Value::Sort(..), Value::Sort(..)) = sorts {
        stand_at(check, at_node(node));
        check.has_type(found, expected, |check| {
            let environment = check.run().environment;
            Ok::<_, Stop>(check.evaluate(term, environment)?)
        })?;
        return Ok(());
    }
    fits(check, found, expected, at_node(node))
}

/// An operand of a call the checker writes for a form of the language,
/// as an operator or a literal (`operators.rs`, `literals.rs`).
#[derive(Clone, Copy)]
pub(crate) enum Operand {
    /// A part of the source, walked against the type of its binder.
    Node(Node),
    /// A part walked apart to find its type, or a term the checker
    /// wrote for it: the term, its type, how many binders were open
    /// when it was written, and the walk, which stands where the
    /// binder holds it.
    Walked {
        node: Node,
        term: Term,
        type_: Value<Unknown>,
        depth: u32,
        apart: Option<luminus_kernel::Apart>,
    },
}

/// Walks a part apart, to find its type before the call it is an
/// operand of is known.
pub(crate) fn walked(check: &mut Ck<'_>, node: Node) -> Elab<Operand> {
    let (walked, apart) = check.apart(|check| infer(check, node));
    let (term, type_) = walked?;
    Ok(Operand::Walked {
        node,
        term,
        type_,
        depth: check.run().builder.depth(),
        apart: Some(apart),
    })
}

/// The rule of a call of a function of the library, over operands the
/// checker gives: each fills the binder of its name where it has one
/// and the function a binder so named, and the next binder that writes
/// no default otherwise. A binder none fills is left out, as in a call
/// of the source.
pub(crate) fn call_written(
    check: &mut Ck<'_>,
    node: Node,
    function: Term,
    function_type: Value<Unknown>,
    operands: &[(Option<&str>, Operand)],
) -> Elab<(Term, Value<Unknown>)> {
    let telescope = check.telescope(function_type)?;
    let signs = check.signature(&telescope)?;
    let mut filled: Vec<Option<Operand>> = vec![None; signs.len()];
    let mut by_position = Vec::new();
    for (name, operand) in operands {
        let named = name.and_then(|name| {
            signs
                .iter()
                .position(|sign| sign.name.as_deref() == Some(name))
        });
        match named.filter(|position| filled[*position].is_none()) {
            Some(position) => filled[position] = Some(*operand),
            None => by_position.push(*operand),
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
    let written = check.run().written_terms.len();
    let depth = check.run().builder.depth();
    let environment = check.run().environment;
    let called = check.argument(function, environment)?;
    stand_at(check, at_node(node));
    let subject = check.subject();
    let result = check.call(
        called,
        function_type,
        &subject,
        signs.len(),
        |check, parameter| {
            let position = parameter.position;
            match filled[position] {
                Some(Operand::Node(entry)) => {
                    argument(check, node, Some(entry), parameter, &signs[position])
                }
                Some(Operand::Walked {
                    node: at,
                    term,
                    type_,
                    depth,
                    apart,
                }) => {
                    if let Some(apart) = apart {
                        check.stands(apart);
                    }
                    let term = check.run_mut().raised(term, depth);
                    has(check, at, term, type_, parameter.type_)?;
                    let run = check.run_mut();
                    run.push_term(term);
                    let environment = run.environment;
                    Ok(check.argument(term, environment)?)
                }
                None => argument(check, node, None, parameter, &signs[position]),
            }
        },
    )?;
    let run = check.run_mut();
    let terms = run.take_terms(written);
    let function = run.raised(function, depth);
    Ok((run.builder.application(function, &terms), result))
}

/// The field of that number of a value the checker wrote, with its
/// type.
pub(crate) fn field_written(
    check: &mut Ck<'_>,
    term: Term,
    type_: Value<Unknown>,
    field: u32,
) -> Elab<(Term, Value<Unknown>)> {
    let environment = check.run().environment;
    let value = check.argument(term, environment)?;
    let subject = check.subject();
    let (field_type, _) = check.projection(type_, value, &subject, field)?;
    Ok((check.run_mut().builder.projection(term, field), field_type))
}

/// The type a constructor is asked of, where a former stands before the
/// dot: the former as applied, or with every parameter left out, each
/// found as a binder a call leaves out is.
fn former_applied<'s>(
    check: &mut Ck<'s>,
    former: Node,
    term: Term,
    type_: Value<Unknown>,
) -> Elab<Value<Unknown>> {
    let environment = check.run().environment;
    let value = check.evaluate(term, environment)?;
    let weak = check.weak_head(value)?;
    let (Shape::Rigid(_, None), _) = check.shape(weak)? else {
        return Ok(value);
    };
    let weak_type = check.weak_head(type_)?;
    let (Shape::FunctionType, _) = check.shape(weak_type)? else {
        return Ok(value);
    };
    let telescope = check.telescope(type_)?;
    let signs = check.signature(&telescope)?;
    let written = check.run().written_terms.len();
    let subject = check.subject();
    check.call(value, type_, &subject, signs.len(), |check, parameter| {
        let position = parameter.position;
        argument(check, former, None, parameter, &signs[position])
    })?;
    let run = check.run_mut();
    let terms = run.take_terms(written);
    let applied = run.builder.application(term, &terms);
    Ok(check.evaluate(applied, environment)?)
}

/// A constructor of the type expected, with its entries: the parameters of
/// the type are those the type expected gives, and the entries are the
/// fields.
fn construct<'s>(
    check: &mut Ck<'s>,
    node: Node,
    expected: Value<Unknown>,
    name: Which,
    entries: Option<Children<'s>>,
) -> Elab<Term> {
    // A some-type is the one tuple type a constructor goes through.
    if let Some(count) = crate::some::fields(check, expected)? {
        return crate::some::through(check, node, expected, count, |check, type_| {
            check.nested(|check| construct(check, node, type_, name, entries))
        });
    }
    let Constructing {
        head,
        declared,
        count,
        parameters,
    } = constructing(check, node, expected, name)?;
    let weak = check.weak_head(declared)?;
    let callee = builds(check, expected)?;
    let entries = entries.into_iter().flatten();
    let (Shape::FunctionType, _) = check.shape(weak)? else {
        read_entries(check, node, entries, &[], callee, Entries::Values, true)?;
        fits(check, declared, expected, at_node(node))?;
        return Ok(head);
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
    let written_terms = check.run().written_terms.len();
    let subject = check.subject();
    let environment = check.run().environment;
    let built = check.argument(head, environment)?;
    let result = check.call(
        built,
        declared,
        &subject,
        signs.len(),
        |check, parameter| {
            let position = parameter.position;
            match parameters.filter(|_| position < count) {
                Some(parameters) => {
                    let value = check.argument_at(parameters, position)?;
                    let term = write_back(check, value)?;
                    check.run_mut().push_term(term);
                    Ok::<_, Stop>(value)
                }
                None => argument(
                    check,
                    node,
                    fields[position - count],
                    parameter,
                    &signs[position],
                ),
            }
        },
    )?;
    fits(check, result, expected, at_node(node))?;
    let run = check.run_mut();
    let terms = run.take_terms(written_terms);
    Ok(run.builder.application(head, &terms))
}

/// The constructor of that number of the type expected, over the one
/// field `field` writes against the type the constructor asks: what a
/// literal of a `type` whose values are written with a number stands
/// for, as a negative number at the `Integer`.
pub(crate) fn construct_numbered(
    check: &mut Ck<'_>,
    node: Node,
    expected: Value<Unknown>,
    number: u32,
    field: impl FnOnce(&mut Ck<'_>, Value<Unknown>) -> Elab<Term>,
) -> Elab<Term> {
    let Constructing {
        head,
        declared,
        count,
        parameters,
    } = constructing(check, node, expected, Which::Numbered(number))?;
    let telescope = check.telescope(declared)?;
    let signs = check.signature(&telescope)?;
    let written_terms = check.run().written_terms.len();
    let subject = check.subject();
    let environment = check.run().environment;
    let built = check.argument(head, environment)?;
    let mut field = Some(field);
    let result = check.call(
        built,
        declared,
        &subject,
        signs.len(),
        |check, parameter| {
            let position = parameter.position;
            let term = match parameters.filter(|_| position < count) {
                Some(parameters) => {
                    let value = check.argument_at(parameters, position)?;
                    write_back(check, value)?
                }
                None => match field.take() {
                    Some(field) => field(check, parameter.type_)?,
                    None => return Err(Stop::from(luminus_kernel::Wrong::ArgumentCount)),
                },
            };
            let run = check.run_mut();
            run.push_term(term);
            let environment = run.environment;
            Ok::<_, Stop>(check.argument(term, environment)?)
        },
    )?;
    fits(check, result, expected, at_node(node))?;
    let run = check.run_mut();
    let terms = run.take_terms(written_terms);
    Ok(run.builder.application(head, &terms))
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
    head: Term,
    /// Its declared type there.
    declared: Value<Unknown>,
    /// How many of its binders are parameters of the type.
    count: usize,
    /// The arguments of the type expected, which give those parameters.
    parameters: Option<luminus_kernel::Arguments>,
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
        return Err(unknown_constructor(check, node, written, &[]));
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

    let run = check.run_mut();
    let (target, site) = match mentioned.block {
        None => (Target::Own(constructor.member), None),
        Some(block) => (
            run.import(block, constructor.member),
            block.has_levels().then(|| run.site()),
        ),
    };
    let head = run.builder.mention(target, site);
    let declared = check.mention_type(target, site)?;
    Ok(Constructing {
        head,
        declared,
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

/// The mark and the type of a type written with a mark at its head.
pub(crate) fn marked_type(check: &Ck<'_>, declared_type: Node) -> (Option<Class>, Node) {
    let statement = check.run().statement;
    match statement.expression(declared_type) {
        Expression::Marked {
            mark: Some(mark),
            constant: false,
            operand,
        } if !matches!(statement.expression(operand), Expression::Sort) => {
            (Some(class_of(mark)), operand)
        }
        _ => (None, declared_type),
    }
}

/// The mark of a binder, the type of its type, and its type.
type MarkSortAndType = (Option<Class>, (Value<Unknown>, Value<Unknown>));

/// What a binder of the source writes, kept from the walk of its type to
/// the opening of its variable.
#[derive(Clone, Copy, Default)]
struct WrittenBinder {
    type_: Option<Term>,
    mark: Option<Class>,
    default: Option<Default>,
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
}

impl Item {
    fn node(self) -> Node {
        match self {
            Self::Binder(node) | Self::Hole(node) => node,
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
        if let BinderForm::Binder { declared_type, .. } = statement.binder(binder) {
            argument_holes(statement, declared_type, &mut holes);
            items.extend(holes.drain(..).map(Item::Hole));
        }
        items.push(Item::Binder(binder));
    }
    items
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
struct SourceBinders<'a> {
    binders: &'a [Item],
    /// Where the binders of the function whose result these are start in
    /// the scope: a bare name then names one of them.
    parameters: Option<usize>,
    written: Cell<WrittenBinder>,
}

impl<'a> SourceBinders<'a> {
    fn new(check: &mut Ck<'_>, binders: &'a [Item]) -> Self {
        Self {
            binders,
            parameters: check.run_mut().result_parameters.take(),
            written: Cell::default(),
        }
    }

    /// The type of a binder: the one it writes, or, for a bare name of a
    /// result, the type and the mark of the parameter of that name.
    fn binder(
        &self,
        check: &mut Ck<'_>,
        position: usize,
        inside: luminus_kernel::Environment,
    ) -> Elab<MarkSortAndType> {
        check.run_mut().environment = inside;
        let statement = check.run().statement;
        let binder = match self.binders[position] {
            Item::Binder(binder) => binder,
            Item::Hole(hole) => {
                // Its type is what the walk of the binder after it asks of
                // the `_`.
                let (type_term, type_value) = unknown(check, Value::sort(None), hole)?;
                self.written.set(WrittenBinder {
                    type_: Some(type_term),
                    mark: None,
                    default: None,
                });
                return Ok((None, (Value::sort(None), type_value)));
            }
        };
        let (mark, type_term, sort, type_value) = match statement.binder(binder) {
            BinderForm::Binder { declared_type, .. } => {
                let (mark, type_node) = marked_type(check, declared_type);
                // A fact the type leaves out is found among the binders
                // before this one, while they are in scope.
                let since = crate::unify::Since::begin(check);
                let (type_term, sort) = written_type(check, type_node)?;
                crate::unify::settle_hypotheses(check, since)?;
                let type_value = check.evaluate(type_term, inside)?;
                // What the rule says of the mark is said at the type as
                // written.
                stand_at(check, at_node(declared_type));
                (mark, type_term, sort, type_value)
            }
            BinderForm::Given { name, .. } => {
                let run = check.run();
                let written = statement.token_text(name);
                let parameter = run
                    .find_depth(written)
                    .filter(|depth| self.parameters.is_some_and(|from| *depth >= from))
                    .map(|depth| &run.scope[depth]);
                let Some((Value::Local(local), mark)) =
                    parameter.map(|entry| (entry.local, run.binders[entry.binder as usize].mark))
                else {
                    return Err(check.run_mut().error(
                        Code::TupleValueWhereTypeIsExpected,
                        at_token(name),
                        Message::new("`{name}` names no parameter: a field is `name: type`")
                            .with("name", text(written)),
                    ));
                };
                let type_value = check.local_type(local);
                let type_term = write_back(check, type_value)?;
                stand_at(check, at_token(name));
                (mark, type_term, Value::sort(None), type_value)
            }
            _ => return Err(not_read(check, binder, "this binder")),
        };
        self.written.set(WrittenBinder {
            type_: Some(type_term),
            mark,
            default: None,
        });
        Ok((mark, (sort, type_value)))
    }

    /// What a binder writes for a call that leaves it out: nothing, `= _`,
    /// or a default, which has the type of the binder.
    fn default(
        &self,
        check: &mut Ck<'_>,
        position: usize,
        inside: luminus_kernel::Environment,
        type_: Value<Unknown>,
    ) -> Elab<Default> {
        check.run_mut().environment = inside;
        let statement = check.run().statement;
        let mut written = self.written.get();
        let binder = match self.binders[position] {
            Item::Binder(binder) => binder,
            Item::Hole(hole) => {
                stand_at(check, at_node(hole));
                written.default = Some(Default::Found);
                self.written.set(written);
                return Ok(Default::Found);
            }
        };
        let (BinderForm::Binder { default, .. } | BinderForm::Given { default, .. }) =
            statement.binder(binder)
        else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let default = match default {
            None => Default::Written,
            Some(node) if matches!(statement.expression(node), Expression::Hole) => Default::Found,
            Some(node) => Default::Given(check_against(check, node, type_)?),
        };
        // What the rule says of the default is said at the binder.
        stand_at(check, at_node(binder));
        written.default = Some(default);
        self.written.set(written);
        Ok(default)
    }

    /// Opens the variable of a binder, and brings it into scope.
    fn bound(&self, check: &mut Ck<'_>, position: usize, local: Value<Unknown>) {
        let run = check.run_mut();
        let statement = run.statement;
        let WrittenBinder {
            type_: Some(type_),
            mark,
            default: Some(default),
        } = self.written.get()
        else {
            return;
        };
        let written = match self.binders[position] {
            Item::Hole(hole) => {
                if let Value::Local(local) = local {
                    run.signature_holes
                        .push((hole, run.scope.len() as u32, local));
                }
                None
            }
            Item::Binder(binder) => match statement.binder(binder) {
                BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
                    Some(statement.token_text(name))
                }
                _ => return,
            },
        };
        let variable = run.builder.bind();
        let name = written.map(|written| run.builder.name(written));
        run.written_binders.push((
            variable,
            Binder {
                type_,
                name,
                mark,
                default,
            },
        ));
        run.enter_marked(written, local, mark);
    }
}

/// The rule of a function type over the binders of the source, with what
/// gives the result: the term, the type it has, which is a sort, and its
/// kind, the one `stated` or the one the rule finds. `builds` says the
/// binders are the fields of a constructor. The scope is left as it was
/// found.
pub(crate) fn binders_to<'s>(
    check: &mut Ck<'s>,
    stated: Option<Kind>,
    builds: bool,
    binders: &[Item],
    result: impl FnOnce(&mut Ck<'s>) -> Elab<(Term, Value<Unknown>)>,
) -> Elab<(Term, Value<Unknown>, Kinded<Unknown>)> {
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    let written = run.written_binders.len();
    let holes = run.signature_holes.len();
    let source = SourceBinders::new(check, binders);
    let (type_, kind) = check.function_type(
        environment,
        binders.len(),
        stated,
        builds,
        |check, position, inside| source.binder(check, position, inside),
        |check, position, inside, type_| source.default(check, position, inside, type_),
        |check, position, local| source.bound(check, position, local),
        |check, inside| {
            let run = check.run_mut();
            run.environment = inside;
            run.result_parameters = Some(depth);
            // A fact the result leaves out is found among the binders,
            // while they are in scope.
            let since = crate::unify::Since::begin(check);
            let (term, sort) = result(check)?;
            crate::unify::settle_hypotheses(check, since)?;
            let run = check.run_mut();
            run.result_parameters = None;
            run.push_term(term);
            Ok::<_, Stop>((sort, check.evaluate(term, inside)?))
        },
    )?;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    run.signature_holes.truncate(holes);
    let (result, _) = run.written_terms.pop().expect("the result was written");
    let binders = run.written_binders.split_off(written);
    Ok((
        run.builder.function_type(kind, &binders, result),
        type_,
        kind,
    ))
}

/// The rule of a tuple type over the binders of the source: the term, and
/// the type it has, which is a sort. Where it is the result of a function,
/// a `_` in the place of an argument is a field with no name. The scope is
/// left as it was found.
fn tuple_type(check: &mut Ck<'_>, binders: &[Node]) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    let written = run.written_binders.len();
    let holes = run.signature_holes.len();
    let binders = &if run.result_parameters.is_some() {
        of_signature(check, binders)
    } else {
        as_written(binders)
    };
    let source = SourceBinders::new(check, binders);
    let type_ = check.tuple_type(
        environment,
        binders.len(),
        |check, position, inside| source.binder(check, position, inside),
        |check, position, inside, type_| source.default(check, position, inside, type_),
        |check, position, local| source.bound(check, position, local),
    )?;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    run.signature_holes.truncate(holes);
    let binders = run.written_binders.split_off(written);
    Ok((run.builder.tuple_type(&binders), type_))
}

/// The rule of a tuple over the entries of the source, against the tuple
/// type expected.
fn tuple<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
    expected: Value<Unknown>,
) -> Elab<Term> {
    let weak = check.weak_head(expected)?;
    let signs = match check.shape(weak)? {
        (Shape::TupleType, weak) => {
            let telescope = check.open(weak)?;
            check.signature(&telescope)?
        }
        (Shape::Unknown { .. }, _) => {
            let (term, found) = tuple_of_its_fields(check, node, entries)?;
            fits(check, found, expected, at_node(node))?;
            return Ok(term);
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
    let callee = builds(check, expected)?;
    let fields = read_entries(check, node, entries, &signs, callee, Entries::Values, true)?;
    let written = check.run().written_terms.len();
    check.tuple(expected, signs.len(), |check, parameter| {
        let position = parameter.position;
        argument(check, node, fields[position], parameter, &signs[position])
    })?;
    let run = check.run_mut();
    let terms = run.take_terms(written);
    Ok(run.builder.tuple(&terms))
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
) -> Elab<(Term, Value<Unknown>)> {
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
        let raised = check.raised();
        // The field stands in the tuple once its type is made: what its
        // walk uses is counted there.
        let (walked, apart) = check.apart(|check| infer(check, form.value));
        let (term, type_) = walked?;
        let term = named(check, form.value, raised, term, type_)?;
        let run = check.run();
        let (depth, environment) = (run.builder.depth(), run.environment);
        let value = check.argument(term, environment)?;
        let held = match (bare, check.force(value)?) {
            (Some(_), Value::Local(local)) => Some(local),
            _ => None,
        };
        fields.push((
            statement.token_text(name),
            term,
            type_,
            value,
            held,
            depth,
            Some(apart),
        ));
    }
    tuple_of(check, node, fields, false)
}

/// A field of a tuple that makes its own type: its name, its term, its
/// type and its value, the local it holds bare, how many binders stood
/// around the term, and the events of its walk where it was walked.
pub(crate) type TupleField<'s> = (
    &'s str,
    Term,
    Value<Unknown>,
    Value<Unknown>,
    Option<luminus_kernel::Local<Unknown>>,
    u32,
    Option<luminus_kernel::Apart>,
);

/// The tuple of these fields, with the type it makes of them. `uses`
/// says that no walk said yet that a field holds its local: the tuple
/// says it where the field stands.
pub(crate) fn tuple_of<'s>(
    check: &mut Ck<'s>,
    node: Node,
    mut fields: Vec<TupleField<'s>>,
    uses: bool,
) -> Elab<(Term, Value<Unknown>)> {
    type Field<'s> = TupleField<'s>;
    let environment = check.run().environment;
    // A local that several fields hold, and that the type of a field
    // after the first of them names, is named by the first: after the
    // last, a field states that each other one equals the first.
    // `equal_to` holds, for such a field, the two fields it is about.
    let mut equal_to: Vec<Option<(usize, usize)>> = vec![None; fields.len()];
    let mut at = 0;
    while at < fields.len() {
        let position = at;
        at += 1;
        let Some(held) = fields[position].4 else {
            continue;
        };
        let holds = |field: &Field<'s>| field.4 == Some(held);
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
            if check.names_local(later.2, held)? {
                names_it = true;
                break;
            }
        }
        if !names_it {
            continue;
        }
        let (_, _, of, value, _, _, _) = fields[position];
        let (stated, proof) = reflexivity(check, node, of, value)?;
        let depth = check.run().builder.depth();
        let proved = check.argument(proof, environment)?;
        for (added, other) in others.iter().enumerate() {
            let after = last + 1 + added;
            fields.insert(after, ("", proof, stated, proved, None, depth, None));
            equal_to.insert(after, Some((position, *other)));
        }
    }
    let run = check.run_mut();
    let depth = run.scope.len();
    let written = run.written_binders.len();
    let naming = std::cell::RefCell::new(Vec::new());
    let mut named = Vec::new();
    // The variable and the type of each field of the type written so far.
    let binders: std::cell::RefCell<Vec<Value<Unknown>>> = std::cell::RefCell::new(Vec::new());
    let mut types: Vec<Value<Unknown>> = Vec::new();
    let sort = check.tuple_type(
        environment,
        fields.len(),
        |check, position, inside| {
            check.run_mut().environment = inside;
            let (name, _, type_, _, _, _, _) = fields[position];
            let type_term = match equal_to[position] {
                // The other field equals the first, at the type of the
                // first.
                Some((first, other)) => {
                    let sides = [
                        types[first],
                        binders.borrow()[other],
                        binders.borrow()[first],
                    ];
                    let stated = equal_in_file(check, node, sides)?;
                    write_back(check, stated)?
                }
                None => quote_naming(
                    check,
                    type_,
                    QuoteTarget::Here,
                    &naming.borrow(),
                    &mut named,
                )
                .map_err(escaped)?,
            };
            let type_value = check.evaluate(type_term, inside)?;
            types.push(type_value);
            // A field whose value is a local held `ghost` is marked so,
            // where its type does not already say it.
            let run = check.run();
            let held_ghost = fields[position]
                .4
                .and_then(|local| run.locals.get(&local))
                .is_some_and(|binder| run.binders[*binder as usize].mark == Some(Class::Ghost));
            let mark = (held_ghost
                && !matches!(
                    check.held(None, type_value, luminus_kernel::Held::Linear),
                    Ok(luminus_kernel::Held::Ghost)
                ))
            .then_some(Class::Ghost);
            let run = check.run_mut();
            let variable = run.builder.bind();
            let name = equal_to[position].is_none().then(|| run.builder.name(name));
            run.written_binders.push((
                variable,
                Binder {
                    type_: type_term,
                    name,
                    mark,
                    default: Default::Written,
                },
            ));
            Ok::<_, Stop>((mark, (Value::sort(None), type_value)))
        },
        |_, _, _, _| Ok(Default::Written),
        |check, position, local| {
            binders.borrow_mut().push(local);
            let run = check.run_mut();
            if let Some(held) = fields[position].4
                && !naming.borrow().iter().any(|(named, _)| *named == held)
            {
                naming.borrow_mut().push((held, run.scope.len() as u32));
            }
            run.enter(None, local);
        },
    )?;
    check.is_sort(sort)?;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    let binders = run.written_binders.split_off(written);
    let type_term = run.builder.tuple_type(&binders);
    let type_ = check.evaluate(type_term, environment)?;
    check.tuple(type_, fields.len(), |check, parameter| {
        let (_, _, found, value, held, _, apart) = fields[parameter.position];
        if let Some(apart) = apart {
            check.stands(apart);
        }
        if let (true, Some(local)) = (uses, held) {
            check.mention_local(local);
        }
        fits(check, found, parameter.type_, at_node(node))?;
        Ok::<_, Stop>(value)
    })?;
    let run = check.run_mut();
    let terms: Vec<Term> = fields
        .iter()
        .map(|field| run.raised(field.1, field.5))
        .collect();
    Ok((run.builder.tuple(&terms), type_))
}

/// The `Equal` declared in the file at a type and two sides; an error
/// that names the declaration where there is none.
pub(crate) fn equal_in_file(
    check: &mut Ck<'_>,
    node: Node,
    sides: [Value<Unknown>; 3],
) -> Elab<Value<Unknown>> {
    let equal = match known_name(check, "Equal")? {
        Some((former, _)) => {
            let former = check.evaluate(former, luminus_kernel::Environment::EMPTY)?;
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

/// The proof that a value of a type equals itself: the type
/// `Equal(of, value, value)` and the one constructor of `Equal` at it.
fn reflexivity(
    check: &mut Ck<'_>,
    node: Node,
    of: Value<Unknown>,
    value: Value<Unknown>,
) -> Elab<(Value<Unknown>, Term)> {
    let stated = equal_in_file(check, node, [of, value, value])?;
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
    let mut given = Vec::with_capacity(count);
    for position in 0..count {
        let parameter = check.argument_at(arguments, position)?;
        given.push(write_back(check, parameter)?);
    }
    let run = check.run_mut();
    let (target, site) = match mentioned.block {
        None => (Target::Own(constructor), None),
        Some(block) => (
            run.import(block, constructor),
            block.has_levels().then(|| run.site()),
        ),
    };
    let head = run.builder.mention(target, site);
    let proof = match given.is_empty() {
        true => head,
        false => run.builder.application(head, &given),
    };
    Ok((stated, proof))
}

/// The statements of a block being written as one sequence, and the frame
/// of the kernel's sequence its names fill.
pub(crate) struct Writing<'s> {
    pub(crate) sequence: Sequence,
    pub(crate) statements: Vec<Bound>,
    names: Vec<(Variable, Option<Name>)>,
    /// The names the statement in work bound, to refuse one bound twice.
    in_statement: Vec<&'s str>,
    /// The statements that took a value apart, which end with the
    /// sequence, the last first.
    pub(crate) taken: Vec<Taking<Unknown>>,
    /// Whether a statement opened a proof with a field of data before
    /// the type of the sequence was known: the type is then to be a
    /// proposition (`luminus_kernel`, `gives_a_proof`).
    pub(crate) owes_proof: bool,
    /// Whether a part that gives a new value was bound in front of a
    /// statement of the sequence: the sequence then holds a new value,
    /// and gives one to whatever it stands in.
    pub(crate) holds_new_value: bool,
}

impl<'s> Writing<'s> {
    pub(crate) fn new(check: &mut Ck<'s>, names: usize) -> Self {
        let environment = check.run().environment;
        Self {
            sequence: check.sequence(environment, names.max(1)),
            statements: Vec::new(),
            names: Vec::new(),
            in_statement: Vec::new(),
            taken: Vec::new(),
            owes_proof: false,
            holds_new_value: false,
        }
    }

    /// Makes room for `names` more names: where the frame has none left,
    /// a frame twice as large goes on inside it.
    pub(crate) fn reserve(&mut self, check: &mut Ck<'s>, names: usize) {
        check.room(&mut self.sequence, names);
    }

    /// A statement that binds a term already written, of the type found
    /// for it, to a name or to none. The answer is the level of its
    /// binder.
    pub(crate) fn bind_term(
        &mut self,
        check: &mut Ck<'s>,
        term: Term,
        type_: Value<Unknown>,
        name: Option<Token>,
    ) -> Elab<u32> {
        let binding = self.bound_term(check, term, type_, None, None)?;
        self.name(check, name, binding)
    }

    /// The same of a term that is a local: the statement uses the local
    /// where its value stands, as the walk of the term would say.
    pub(crate) fn bind_local(
        &mut self,
        check: &mut Ck<'s>,
        term: Term,
        type_: Value<Unknown>,
        name: Option<Token>,
        local: Option<luminus_kernel::Local<Unknown>>,
    ) -> Elab<u32> {
        let binding = self.bound_term(check, term, type_, None, local)?;
        self.name(check, name, binding)
    }

    /// A statement that binds a term already written to a name of the
    /// scope, which it hides from here on: where a branch learns that a
    /// variable is a value and the term cannot say so, the name of the
    /// variable is bound to the value.
    pub(crate) fn bind_in_place_of(
        &mut self,
        check: &mut Ck<'s>,
        term: Term,
        type_: Value<Unknown>,
        written: &'s str,
        mark: Option<Class>,
    ) -> Elab<()> {
        let binding = self.bound_term(check, term, type_, mark, None)?;
        let run = check.run_mut();
        let variable = run.builder.bind();
        let name = run.builder.name(written);
        self.names.push((variable, Some(name)));
        run.enter(Some(written), binding);
        run.environment = self.sequence.inside();
        Ok(())
    }

    /// The statement that binds a term already written, of the type
    /// found for it, held as a mark says, and the binding the rule gives
    /// it.
    fn bound_term(
        &mut self,
        check: &mut Ck<'s>,
        term: Term,
        type_: Value<Unknown>,
        mark: Option<Class>,
        local: Option<luminus_kernel::Local<Unknown>>,
    ) -> Elab<Value<Unknown>> {
        self.reserve(check, 1);
        let type_term = write_back(check, type_)?;
        let binding = check.bind_statement(
            &mut self.sequence,
            mark,
            |_, _| Ok::<_, Stop>(Some((Value::sort(None), type_))),
            |check, inside, _| {
                if let Some(local) = local {
                    check.mention_local(local);
                }
                Ok((check.argument(term, inside)?, type_))
            },
        )?;
        self.statements.push(Bound::Bind {
            type_: type_term,
            mark,
            value: term,
        });
        Ok(binding)
    }

    /// Brings a name the rule of a statement bound into scope, and opens
    /// its binder. The answer is the level of the binder, by which it is
    /// mentioned.
    pub(crate) fn name(
        &mut self,
        check: &mut Ck<'s>,
        name: Option<Token>,
        binding: Value<Unknown>,
    ) -> Elab<u32> {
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
        let variable = run.builder.bind();
        let name = written.map(|written| run.builder.name(written));
        self.names.push((variable, name));
        let level = run.scope.len() as u32;
        run.enter(written, binding);
        run.environment = self.sequence.inside();
        Ok(level)
    }

    /// Brings into scope a name the program cannot write, of a part bound
    /// in front of its statement: `text` is the part as written. The
    /// answer is the level of its binder.
    pub(crate) fn unnamed(
        &mut self,
        check: &mut Ck<'s>,
        text: &str,
        binding: Value<Unknown>,
    ) -> u32 {
        let run = check.run_mut();
        let variable = run.builder.bind();
        let name = run.builder.name(text);
        self.names.push((variable, Some(name)));
        let level = run.scope.len() as u32;
        run.enter(None, binding);
        run.environment = self.sequence.inside();
        level
    }

    /// The sequence of the statements over a result, and the scope as it
    /// was at `depth`.
    pub(crate) fn finish(
        self,
        check: &mut Ck<'s>,
        depth: usize,
        environment: luminus_kernel::Environment,
        result: Term,
    ) -> Term {
        // What a statement that took a value apart learned holds to here.
        let took = !self.taken.is_empty();
        for taking in self.taken.into_iter().rev() {
            check.take_ends(taking);
        }
        if took {
            crate::elaboration::sync_refinement(check);
        }
        // A part bound in front was counted as bound for the statement
        // it stood in. The statement that names it is of this sequence,
        // which the rules read as they read any statement whose value
        // is a new one: what holds a new value gives one.
        if self.holds_new_value {
            check.gives_new_value();
        }
        let run = check.run_mut();
        run.leave(depth);
        run.environment = environment;
        run.builder.sequence(&self.statements, &self.names, result)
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
    expected: Option<Value<Unknown>>,
) -> Elab<(Term, Value<Unknown>)> {
    let mut items: Vec<Node> = items.collect();
    let value = if has_value { items.pop() } else { None };
    if items.is_empty() {
        // What the value leaves out is answered by a hypothesis while the
        // scope of the block stands; the rest waits for the statement
        // around the block.
        let since = Since::begin(check);
        let written = block_value(check, node, value, expected)?;
        crate::unify::settle_hypotheses(check, since)?;
        return Ok(written);
    }
    let run = check.run();
    let (depth, environment) = (run.scope.len(), run.environment);
    // A name the block binds to a module is bound to the end of the
    // block.
    let aliases = run.aliases;
    // The block is a front: a part of a statement, or of its value, that
    // gives a new value is bound in it.
    let writing = Writing::new(check, items.len());
    check.run_mut().fronts.push(Front::Writing(writing));
    check.run_mut().block_types.push(expected);
    let mut walked = Ok(());
    for item in items {
        let since = Since::begin(check);
        walked = statement(check, item)
            .and_then(|()| settle_statement(check, since))
            .map_err(|stop| blame(check, stop, at_node(item)));
        if walked.is_err() {
            break;
        }
    }
    // A statement that takes a value apart with other branches gave the
    // block the type those branches have.
    let expected = check.run_mut().block_types.pop().flatten();
    walked?;
    let since = Since::begin(check);
    let (term, type_) = block_value(check, node, value, expected)?;
    crate::unify::settle_hypotheses(check, since)?;
    if matches!(check.run().fronts.last(), Some(Front::Writing(writing)) if writing.owes_proof) {
        check.gives_a_proof(type_)?;
    }
    check.run_mut().aliases = aliases;
    let Some(Front::Writing(writing)) = check.run_mut().fronts.pop() else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok((writing.finish(check, depth, environment, term), type_))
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
fn block_value(
    check: &mut Ck<'_>,
    node: Node,
    value: Option<Node>,
    expected: Option<Value<Unknown>>,
) -> Elab<(Term, Value<Unknown>)> {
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
            if !takes_its_type && matches!(check.is_the_unit(expected), Ok(true)) {
                let (term, found) = infer(check, value)?;
                if !matches!(check.is_the_unit(found), Ok(true) | Err(_)) {
                    return Err(check.run_mut().error(
                        Code::BlockHasValue,
                        at_node(value),
                        Message::new("no value is expected here: end the statement with `;`"),
                    ));
                }
                fits(check, found, expected, at_node(value))?;
                return Ok((term, expected));
            }
            Ok((check_against(check, value, expected)?, expected))
        }
        (Some(value), None) => infer(check, value),
        (None, None) => unit(check, node),
        (None, Some(expected)) => {
            let weak = check.weak_head(expected)?;
            let term = match check.shape(weak)? {
                // A body that ends with no value leaves every field of a
                // result tuple out.
                (Shape::TupleType, _) => tuple(check, node, std::iter::empty(), expected)?,
                (Shape::Rigid(..), _) => construct(check, node, expected, Which::Only, None)?,
                (Shape::Unknown { .. }, _) => {
                    let (term, found) = unit(check, node)?;
                    fits(check, found, expected, at_node(node))?;
                    term
                }
                _ => return Err(no_value(check, node)),
            };
            Ok((term, expected))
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

/// The prelude's `Unit` as a type, with its term: what a function with
/// no `->` gives. LUS1004, naming the form, where the run has none.
pub(crate) fn unit_type(check: &mut Ck<'_>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    let Some((term, _)) = known_name(check, "Unit")? else {
        return Err(check.run_mut().error(
            Code::UnknownName,
            at_node(node),
            Message::new(
                "a function with no `->` and a block with no value give a `Unit`, which this run does not have: give the root `std` with its prelude",
            ),
        ));
    };
    let type_ = check.evaluate(term, luminus_kernel::Environment::EMPTY)?;
    Ok((term, type_))
}

/// The value of `Unit` and its type: what a block with no value is where
/// nothing is expected of it.
fn unit(check: &mut Ck<'_>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    let (_, type_) = unit_type(check, node)?;
    Ok((construct(check, node, type_, Which::Only, None)?, type_))
}

/// One statement of a block.
fn statement<'s>(check: &mut Ck<'s>, item: Node) -> Elab<()> {
    let source = check.run().statement;
    if module_bound(check, item)? {
        return Ok(());
    }
    match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type,
            value,
            ..
        } => bind(check, Some(name), declared_type, value).map(|_| ()),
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
                Pattern::Name(name) if others.is_empty() => {
                    bind(check, Some(name), None, value).map(|_| ())
                }
                Pattern::Hole if others.is_empty() => bind(check, None, None, value).map(|_| ()),
                _ => {
                    let subject = check.subject();
                    let raised = check.raised();
                    // A tuple pattern on an operator names its result
                    // and its equation.
                    let (term, type_) = match (source.pattern(pattern), source.expression(value)) {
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
                        _ => infer(check, value)?,
                    };
                    // A value a pattern opens has a name.
                    let term = named(check, value, raised, term, type_)?;
                    let term = with_its_type(check, term, type_)?;
                    let environment = check.run().environment;
                    // The other branches give the value of the block, and
                    // a proof is taken apart for what the block gives.
                    let of_proof = matches!(check.is_proposition(type_), Ok(true));
                    let expected = match others.is_empty() && !of_proof {
                        true => type_,
                        false => block_type(check, item)?,
                    };
                    let mut writing = writing(check)?;
                    writing.new_statement();
                    let written = value;
                    let value = check.argument(term, environment)?;
                    let bound = crate::rows::bind_rows(
                        check,
                        &mut writing,
                        item,
                        written,
                        pattern,
                        &others,
                        (term, type_, value),
                        subject,
                        expected,
                    );
                    front::put(check, writing);
                    bound
                }
            }
        }
        StatementForm::Write { .. } => Err(not_read(check, item, "a write")),
        _ => Err(not_read(check, item, "this statement in a block")),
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
fn bind<'s>(
    check: &mut Ck<'s>,
    name: Option<Token>,
    declared_type: Option<Node>,
    value: Node,
) -> Elab<(u32, Value<Unknown>)> {
    let (mark, declared_type) = match declared_type {
        Some(declared_type) => {
            let (mark, type_node) = marked_type(check, declared_type);
            (mark, Some(type_node))
        }
        None => (None, None),
    };
    let run = check.run();
    let (inside, depth) = (run.environment, run.builder.depth());
    let mut type_term = None;
    let binding = check.bind_type(inside, mark, |check, inside| match declared_type {
        Some(type_node) => {
            let (term, sort) = written_type(check, type_node)?;
            type_term = Some(term);
            Ok::<_, Stop>(Some((sort, check.evaluate(term, inside)?)))
        }
        None => Ok(None),
    })?;
    let run = check.run_mut();
    run.statements_made += 1;
    run.statements_open.push(run.statements_made);
    let (term, type_) = match binding.declared() {
        Some(expected) => (check_against(check, value, expected)?, expected),
        None => infer(check, value)?,
    };
    let run = check.run_mut();
    run.statements_open.pop();
    // The type stands under the names bound in front of the statement
    // while its value was walked.
    let type_term = match type_term {
        Some(written) => run.raised(written, depth),
        None => write_back(check, type_)?,
    };
    // The name is blamed where it is written.
    stand_at(check, name.map_or(at_node(value), at_token));
    let environment = check.run().environment;
    let bound = check.argument(term, environment)?;
    let mut writing = writing(check)?;
    writing.in_statement.clear();
    writing.reserve(check, 1);
    let named = check
        .bind_value(&mut writing.sequence, binding, bound, type_)
        .map_err(Stop::from)
        .and_then(|binding| {
            writing.statements.push(Bound::Bind {
                type_: type_term,
                mark,
                value: term,
            });
            Ok((writing.name(check, name, binding)?, binding))
        });
    front::put(check, writing);
    let (level, binding) = named?;
    if let Value::Local(local) = binding
        && !check.provisional(local).is_empty()
    {
        check.run_mut().provisional.push(local);
    }
    Ok((level, binding))
}

/// The type of the block in work, which the other branches of a statement
/// that takes a value apart give: the type expected of the block, or one
/// left to be found.
fn block_type(check: &mut Ck<'_>, node: Node) -> Elab<Value<Unknown>> {
    if let Some(Some(expected)) = check.run().block_types.last() {
        return Ok(*expected);
    }
    let (_, found) = unknown(check, Value::sort(None), node)?;
    if let Some(expected) = check.run_mut().block_types.last_mut() {
        *expected = Some(found);
    }
    Ok(found)
}

/// What is told the type of a function before its body is read.
pub(crate) type Declare<'a, 's> = &'a mut dyn FnMut(&mut Ck<'s>, Term) -> Elab<()>;

/// What a `function` of the source gives.
pub(crate) struct Written {
    pub(crate) term: Term,
    pub(crate) type_: Value<Unknown>,
    /// The type as a term, where the function has a body.
    pub(crate) type_term: Option<Term>,
}

/// A `function` with its binders and its result written: a function type
/// where it has no body, and otherwise a function, whose type is the one
/// its binders and its result write. `declare` is told that type before
/// the body is read, so that the body may mention the function.
pub(crate) fn function<'s>(
    check: &mut Ck<'s>,
    node: Node,
    mark: Option<Mark>,
    declare: Option<Declare<'_, 's>>,
) -> Elab<Written> {
    let statement = check.run().statement;
    let Expression::Function {
        binders,
        result,
        body,
        ..
    } = statement.expression(node)
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let stated = match mark {
        Some(Mark::Ghost) => Some(Kind::Erased),
        Some(Mark::Tracked) => Some(Kind::Tracked),
        // A function with no `->` states that it runs.
        _ if result.is_none() => Some(Kind::Runs),
        _ => None,
    };
    let binders: Vec<Node> = binders.collect();
    let binders = of_signature(check, &binders);
    let (type_term, sort, _) = binders_to(check, stated, false, &binders, |check| match result {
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
        None => {
            let (term, _) = unit_type(check, node)?;
            Ok((term, Value::sort(None)))
        }
    })?;
    let environment = check.run().environment;
    let type_ = check.evaluate(type_term, environment)?;
    warn_defaults(check, &binders, type_);
    let Some(body) = body else {
        return Ok(Written {
            term: type_term,
            type_: sort,
            type_term: None,
        });
    };
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    if let Some(declare) = declare {
        declare(check, type_term)?;
    } else if check.run().self_function != Some(node) {
        check.run_mut().self_value = None;
    }
    let written = check.run().written_binders.len();
    // The function is of the kind of the type its signature writes.
    let body = check.function(
        type_,
        None,
        binders.len(),
        environment,
        |check, position, inside, mark, expected, local| {
            let run = check.run_mut();
            run.environment = inside;
            // The type of the binder is the term its function type holds.
            let Form::FunctionType { binders: typed, .. } = run.builder.form(type_term) else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            let binder = typed.get(position);
            let variable = run.builder.bind();
            run.written_binders.push((variable, binder));
            let name = match binders[position] {
                Item::Binder(binder) => match run.statement.binder(binder) {
                    BinderForm::Binder { name, .. } => Some(run.statement.token_text(name)),
                    _ => None,
                },
                Item::Hole(_) => None,
            };
            run.enter_marked(name, local, binder.mark);
            stand_at(check, at_node(binders[position].node()));
            Ok::<_, Stop>((mark, expected))
        },
        |check, inside, result| {
            check.run_mut().environment = inside;
            front::body(check, |check| check_against(check, body, result))
        },
    )?;
    let (body, ran, kind) = body;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    let binders = run.written_binders.split_off(written);
    let term = run.builder.function(kind, &binders, body);
    check.function_ran(term, ran);
    Ok(Written {
        term,
        type_,
        type_term: Some(type_term),
    })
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
    expected: Value<Unknown>,
) -> Elab<Term> {
    let statement = check.run().statement;
    let telescope = check.telescope(expected).map_err(|refusal| match refusal {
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
    let opened: std::cell::RefCell<Vec<OpenedBinder>> = std::cell::RefCell::default();
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    let written = run.written_binders.len();
    // A lambda states no kind: it takes that of the type expected.
    let body = check.function(
        expected,
        None,
        names.len(),
        environment,
        |check, position, inside, mark, expected, local| {
            check.run_mut().environment = inside;
            let type_ = write_back(check, expected)?;
            let run = check.run_mut();
            let variable = run.builder.bind();
            let name = names[position].map(|name| run.builder.name(name));
            run.written_binders.push((
                variable,
                Binder {
                    type_,
                    name,
                    mark,
                    default: Default::Written,
                },
            ));
            if let Some(pattern) = patterns[position]
                && !matches!(statement.pattern(pattern), Pattern::Name(_) | Pattern::Hole)
            {
                let level = run.scope.len() as u32;
                opened.borrow_mut().push((pattern, level, expected, local));
            }
            run.enter_marked(names[position], local, mark);
            stand_at(check, at_node(patterns[position].unwrap_or(node)));
            Ok::<_, Stop>((mark, expected))
        },
        |check, inside, result| {
            check.run_mut().environment = inside;
            front::body(check, |check| {
                // Each pattern is a binding of its binder, in order, in
                // front of the body.
                for (pattern, level, type_, local) in opened.take() {
                    let subject = check.subject();
                    if let Value::Local(local) = local {
                        check.mention_local(local);
                    }
                    let term = check.run_mut().builder.at(level);
                    let mut writing = writing(check)?;
                    writing.new_statement();
                    let bound = crate::rows::bind_rows(
                        check,
                        &mut writing,
                        pattern,
                        pattern,
                        pattern,
                        &[],
                        (term, type_, local),
                        subject,
                        result,
                    );
                    front::put(check, writing);
                    bound?;
                }
                check_against(check, body, result)
            })
        },
    )?;
    let (body, ran, kind) = body;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    let binders = run.written_binders.split_off(written);
    let term = run.builder.function(kind, &binders, body);
    check.function_ran(term, ran);
    Ok(term)
}

/// Warns of each binder of a function type that writes `= _` and that
/// no call can find (LUS2053), with the fix that takes `= _` off.
fn warn_defaults(check: &mut Ck<'_>, binders: &[Item], type_: Value<Unknown>) {
    let Ok(positions) = check.defaults_no_call_finds(type_) else {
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
        run.diagnostics.push(diagnostic);
    }
}

/// A binder of a lambda that a pattern takes apart: the pattern, and the
/// level, the type and the variable of the binder.
type OpenedBinder = (Node, u32, Value<Unknown>, Value<Unknown>);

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
    rows: &[(Node, Node)],
    (scrutinee_term, scrutinee_type, scrutinee_value): (Term, Value<Unknown>, Value<Unknown>),
    subject: &Subject,
    expected: Value<Unknown>,
) -> Elab<Option<Term>> {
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
    let (cast, _) = cast_over(
        check,
        of,
        (other, variable),
        (expected, variable),
        (scrutinee_term, scrutinee_type),
        |check, expected| {
            // The cast is typed with nothing refined, so the branch is
            // walked with the name of the variable bound to the other
            // side: where it names the variable, it names that value.
            let run = check.run();
            let (depth, environment) = (run.scope.len(), run.environment);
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
            let mut writing = Writing::new(check, 1);
            let other_term = write_back(check, other)?;
            writing.bind_in_place_of(check, other_term, of, name, mark)?;
            check.run_mut().fronts.push(Front::Writing(writing));
            let walked = check_against(check, *body, expected);
            let Some(Front::Writing(writing)) = check.run_mut().fronts.pop() else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            let walked = walked?;
            Ok(writing.finish(check, depth, environment, walked))
        },
    )?;
    Ok(Some(cast))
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
    (proof_term, proof_type): (Term, Value<Unknown>),
    value: impl FnOnce(&mut Ck<'s>, Value<Unknown>) -> Elab<Term>,
) -> Elab<(Term, Value<Unknown>)> {
    let environment = check.run().environment;
    let of_term = write_back(check, of)?;
    let (from_term, to_term) = (write_back(check, from_side)?, write_back(check, to_side)?);
    let bound = check.run_mut().builder.bind();
    let level = check.run().builder.depth() - 1;
    let over = match crate::quote::quote_abstracting(check, whole, leaf, level) {
        Ok(over) => over,
        Err(escape) => {
            check.run_mut().builder.abandon(level);
            return Err(escaped(escape));
        }
    };
    let binder = Binder {
        type_: of_term,
        name: None,
        mark: None,
        default: Default::Written,
    };
    let run = check.run_mut();
    let family = run.builder.function(Kind::Erased, &[(bound, binder)], over);
    // A function has its type found nowhere: the family is bound with
    // the type it has, a function of the variable to a sort.
    let bound = run.builder.bind();
    let (any_sort, _) = sort(check, None)?;
    let run = check.run_mut();
    let family_type = run
        .builder
        .function_type(Kind::Erased, &[(bound, binder)], any_sort);
    let family_type = check.evaluate(family_type, environment)?;
    let family = with_its_type(check, family, family_type)?;
    let run = check.run_mut();
    let from = run.builder.application(family, &[from_term]);
    let to = run.builder.application(family, &[to_term]);
    let proof = run.builder.ap(family, from_term, to_term, proof_term);
    let (from_value, to_value) = (
        check.evaluate(from, environment)?,
        check.evaluate(to, environment)?,
    );
    let proved = check.ap(
        |check| {
            let type_ = check.infer(family, environment)?;
            Ok::<_, Stop>((check.argument(family, environment)?, type_))
        },
        |_, _| Ok(from_side),
        |_, _| Ok(to_side),
        |_| Ok(proof_type),
    )?;
    let mut cast = None;
    check.cast(
        |_| Ok::<_, Stop>((from_value, Value::sort(None))),
        |_| Ok((to_value, Value::sort(None))),
        |_| Ok(proved),
        |check, expected| {
            cast = Some(value(check, expected)?);
            Ok(())
        },
    )?;
    let Some(cast) = cast else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let cast = check.run_mut().builder.cast(from, to, proof, cast);
    Ok((cast, to_value))
}

/// A proof in scope that two values are equal, in either order: the
/// innermost variable whose type is the `Equal` of the two, with that
/// type and the type of the two sides. O(the scope) comparisons.
fn equation_in_scope(
    check: &mut Ck<'_>,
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
    Ok(None)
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
    found: Value<Unknown>,
    expected: Value<Unknown>,
    path: &mut Vec<u32>,
    pairs: &mut Vec<(Vec<u32>, [Value<Unknown>; 3])>,
) -> Elab<bool> {
    if check.converts_as_it_stands(found, expected)? {
        return Ok(true);
    }
    if let Some(proof) = equation_in_scope(check, found, expected)? {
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
        let proved = check.nested(|check| differing(check, given, asked, path, pairs))?;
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
fn cast_where_equal(
    check: &mut Ck<'_>,
    node: Node,
    term: Term,
    found: Value<Unknown>,
    expected: Value<Unknown>,
) -> Elab<Option<Term>> {
    if check.holds_unknown(found)? || check.holds_unknown(expected)? {
        return Ok(None);
    }
    let mut pairs = Vec::new();
    if !differing(check, found, expected, &mut Vec::new(), &mut pairs)? {
        return Ok(None);
    }
    let (mut term, mut current) = (term, found);
    for (path, [proof, proof_type, of]) in pairs {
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
            return Ok(None);
        };
        let proof_term = write_back(check, proof)?;
        let (value, has) = (term, current);
        let (cast, to) = cast_over(
            check,
            of,
            (from_side, to_side),
            family,
            (proof_term, proof_type),
            |check, from| {
                fits(check, has, from, at_node(node))?;
                Ok(value)
            },
        )?;
        (term, current) = (cast, to);
    }
    if !check.converts_as_it_stands(current, expected)? {
        return Ok(None);
    }
    Ok(Some(term))
}

/// The rule of a `match` over the branches of the source. The motive is
/// the type expected, whatever the scrutinee.
fn match_<'s>(
    check: &mut Ck<'s>,
    node: Node,
    scrutinee: Node,
    branches: Children<'s>,
    expected: Value<Unknown>,
) -> Elab<Term> {
    let subject = check.subject();
    let raised = check.raised();
    let (scrutinee_term, scrutinee_type) = infer(check, scrutinee)?;
    // A scrutinee that gives a new value is bound first.
    let scrutinee_term = named(check, scrutinee, raised, scrutinee_term, scrutinee_type)?;
    let scrutinee_term = with_its_type(check, scrutinee_term, scrutinee_type)?;
    let environment = check.run().environment;
    let scrutinee_value = check.argument(scrutinee_term, environment)?;
    let value = (scrutinee_term, scrutinee_type, scrutinee_value);
    match_on(check, node, scrutinee, branches, value, subject, expected)
}

/// The rule of a `match` once its scrutinee is walked: its term, its type
/// and its value. Where the type of the scrutinee waits on an unknown, so
/// does the `match`.
pub(crate) fn match_on<'s>(
    check: &mut Ck<'s>,
    node: Node,
    scrutinee: Node,
    branches: Children<'s>,
    (scrutinee_term, scrutinee_type, scrutinee_value): (Term, Value<Unknown>, Value<Unknown>),
    subject: Subject,
    expected: Value<Unknown>,
) -> Elab<Term> {
    if let Some(on) = check.waits_on(scrutinee_type)? {
        let step = Step::Match {
            node,
            scrutinee,
            branches,
            value: (scrutinee_term, scrutinee_type, scrutinee_value),
            subject,
            expected,
        };
        return Ok(postpone(check, step, Some(expected), on, at_node(node))?.0);
    }
    let statement = check.run().statement;
    let rows: Vec<(Node, Node)> = branches
        .filter_map(|branch| statement.branch(branch))
        .map(|branch| (branch.pattern, branch.body))
        .collect();
    let value = (scrutinee_term, scrutinee_type, scrutinee_value);
    if let Some(cast) = transport(check, &rows, value, &subject, expected)? {
        return Ok(cast);
    }
    crate::rows::match_rows(check, node, scrutinee, &rows, value, subject, expected)
}
