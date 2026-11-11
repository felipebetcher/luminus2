//! The walk over an expression of the source.
//!
//! `infer` gives the term of an expression and its type; `check_against`
//! gives its term where its type is expected. Neither holds a rule: each
//! form asks the rule of the kernel for it (`luminus_kernel`, `typing.rs`)
//! and gives the rule the type of each part by walking that part here,
//! writing its term on the way. What a rule refuses is blamed on the node
//! of the form that asked it.
//!
//! The entries of a call, of a constructor and of a pattern are read by
//! position, and by name where they write `name =`: which of the two a
//! callee asks is told by the class of its type, which no rule here reads
//! yet.
//!
//! Time: one visit for each node, each O(1) beside the rule it asks and,
//! where a type is written back, its quote. The walk nests on the stack
//! as the source nests, within the bound of the check.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Refusal, Shape, Value};
use luminus_syntax::{BinderForm, Children, Expression, Mark, Node, Pattern, Postfix, Token};
use luminus_terms::{Binder, Class, Default, Form, Kind, Member, Read, Target, Term, Unknown};

use crate::elaboration::{Ck, Elab, Stop, blame, node as at_node, token as at_token};
use crate::names::Constructor;
use crate::quote::{Escape, Target as QuoteTarget, quote};
use crate::unify::fits;

fn text(name: &str) -> Named {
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

/// Writes a value as a term of the scope as it is now.
pub(crate) fn write_back(check: &mut Ck<'_>, value: Value<Unknown>) -> Elab<Term> {
    quote(check, value, QuoteTarget::Here).map_err(|escape| match escape {
        Escape::Waits(unknown) => Stop::Refusal(Refusal::Stuck(unknown)),
        Escape::Wrong(wrong) => wrong.into(),
        Escape::OutOfScope | Escape::Occurs => luminus_kernel::Wrong::Malformed.into(),
    })
}

/// A new unknown of a type, as a term and as its value.
fn unknown<'s>(
    check: &mut Ck<'s>,
    type_: Value<Unknown>,
    node: Node,
) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let place = run.place(at_node(node));
    let (_, term) = run.unknown(type_, place);
    let environment = run.environment;
    Ok((term, check.evaluate(term, environment)?))
}

/// The term of an expression and its type.
pub(crate) fn infer<'s>(check: &mut Ck<'s>, node: Node) -> Elab<(Term, Value<Unknown>)> {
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
    check
        .nested(|check| check_form(check, node, expected))
        .map_err(|stop| blame(check, stop, at_node(node)))
}

/// The term of an expression that is a type, and the type as a value.
pub(crate) fn type_<'s>(check: &mut Ck<'s>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    let (term, sort) = infer(check, node)?;
    check
        .is_sort(sort)
        .map_err(|refusal| blame(check, refusal.into(), at_node(node)))?;
    let environment = check.run().environment;
    Ok((term, check.evaluate(term, environment)?))
}

/// The value of a block that is one expression.
fn only_value<'s>(
    check: &mut Ck<'s>,
    node: Node,
    items: Children<'s>,
    has_value: bool,
) -> Elab<Node> {
    let items: Vec<Node> = items.collect();
    match items[..] {
        [value] if has_value => Ok(value),
        _ => Err(not_read(check, node, "a block with statements")),
    }
}

fn infer_form<'s>(check: &mut Ck<'s>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    let statement = check.run().statement;
    match statement.expression(node) {
        Expression::Name(name) => mention(check, name),
        Expression::Sort => Ok(sort(check, None)),
        Expression::Marked {
            mark,
            constant: false,
            operand,
        } => match (mark, statement.expression(operand)) {
            (Some(mark), Expression::Sort) => Ok(sort(check, Some(class_of(mark)))),
            (mark, Expression::Function { .. }) => {
                function(check, operand, mark, None).map(|written| (written.term, written.type_))
            }
            _ => Err(not_read(check, node, "a mark here")),
        },
        Expression::Hole => {
            let (_, type_) = unknown(check, Value::Sort(None), node)?;
            let (term, _) = unknown(check, type_, node)?;
            Ok((term, type_))
        }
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
            let (_, motive) = unknown(check, Value::Sort(None), node)?;
            let term = match_(check, node, scrutinee, branches, motive)?;
            Ok((term, motive))
        }
        Expression::Block { items, has_value } => {
            let value = only_value(check, node, items, has_value)?;
            infer(check, value)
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
    match statement.expression(node) {
        Expression::Lambda { parameters, body } => lambda(check, parameters, body, expected),
        Expression::Constructor { name } => construct(check, node, expected, Some(name), None),
        Expression::UnnamedConstructor { entries } => {
            construct(check, node, expected, None, Some(entries))
        }
        Expression::Operand {
            primary,
            mut postfixes,
        } if matches!(
            statement.expression(primary),
            Expression::Constructor { .. }
        ) =>
        {
            let Expression::Constructor { name } = statement.expression(primary) else {
                unreachable!("the guard saw a constructor");
            };
            match (
                postfixes.next().map(|node| statement.postfix(node)),
                postfixes.next(),
            ) {
                (Some(Postfix::Call(entries)), None) => {
                    construct(check, node, expected, Some(name), Some(entries))
                }
                _ => Err(not_read(check, node, "what follows this constructor")),
            }
        }
        Expression::Match {
            scrutinee,
            branches,
        } => match_(check, node, scrutinee, branches, expected),
        Expression::Hole => Ok(unknown(check, expected, node)?.0),
        Expression::Block { items, has_value } => {
            let value = only_value(check, node, items, has_value)?;
            check_against(check, value, expected)
        }
        _ => {
            let (term, found) = infer(check, node)?;
            fits(check, found, expected, at_node(node))?;
            Ok(term)
        }
    }
}

fn sort(check: &mut Ck<'_>, class: Option<Class>) -> (Term, Value<Unknown>) {
    let builder = &mut check.run_mut().builder;
    let site = builder.site();
    (builder.sort(class, site), Value::Sort(None))
}

/// A mention of a member of the block in work.
pub(crate) fn own(check: &mut Ck<'_>, member: Member) -> Elab<(Term, Value<Unknown>)> {
    let target = Target::Own(member);
    let term = check.run_mut().builder.mention(target, None);
    Ok((term, check.mention_type(target, None)?))
}

/// A name: a binder in scope, a name of the block in work, or a name of
/// the file that an earlier statement brought.
fn mention<'s>(check: &mut Ck<'s>, name: Token) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let written = run.statement.token_text(name);
    if let Some(entry) = run.find(written) {
        let (local, level) = (entry.local, run.binders[entry.binder as usize].level);
        let term = run.builder.at(level);
        let Value::Local(local) = local else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        return Ok((term, check.local_type(local)));
    }
    let now = run.statement_index;
    let untyped = |run: &mut crate::elaboration::Elaboration<'s>| {
        run.mentions_untyped.get_or_insert(written);
        Stop::Reported
    };
    if let Some(found) = run
        .own
        .get(written)
        .copied()
        .filter(|own| own.statement < now)
    {
        return match found.member {
            Some(member) => own(check, member),
            None => Err(untyped(run)),
        };
    }
    let names = run.names;
    match names
        .entries
        .get(written)
        .filter(|named| named.statement < now)
    {
        Some(named) => match &named.member {
            Some((block, member)) => {
                let target = run.import(block, *member);
                let site = run.builder.site();
                let term = run.builder.mention(target, Some(site));
                Ok((term, check.mention_type(target, Some(site))?))
            }
            None => Err(untyped(run)),
        },
        None => Err(run.error(
            Code::UnknownName,
            at_token(name),
            Message::new("no `{name}` is in scope here").with("name", text(written)),
        )),
    }
}

/// The value nodes of the entries of a call, one for each binder in the
/// order of the binders: an entry `name = e` goes to the binder of that
/// name, and the others fill what is left in order.
fn arrange<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: Option<Children<'s>>,
    binders: &[Option<String>],
) -> Elab<Vec<Option<Node>>> {
    let statement = check.run().statement;
    let mut filled: Vec<Option<Node>> = vec![None; binders.len()];
    let mut by_position = Vec::new();
    for entry in entries.into_iter().flatten() {
        let entry_form = statement.entry(entry);
        let Some(name) = entry_form.name else {
            by_position.push(entry_form.value);
            continue;
        };
        let written = statement.token_text(name);
        let position = binders
            .iter()
            .position(|binder| binder.as_deref() == Some(written));
        match position {
            None => {
                return Err(check.run_mut().error(
                    Code::NoBinderOfThatName,
                    at_token(name),
                    Message::new("no binder is named `{name}`").with("name", text(written)),
                ));
            }
            Some(position) if filled[position].is_some() => {
                return Err(check.run_mut().error(
                    Code::EntryMissingOrGivenTwice,
                    at_token(name),
                    Message::new("`{name}` is given twice").with("name", text(written)),
                ));
            }
            Some(position) => filled[position] = Some(entry_form.value),
        }
    }
    let mut by_position = by_position.into_iter();
    for slot in filled.iter_mut().filter(|slot| slot.is_none()) {
        *slot = by_position.next();
    }
    if by_position.next().is_some() {
        return Err(check.run_mut().error(
            Code::WrongNumberOfArguments,
            at_node(node),
            Message::new("more entries than binders: {count} are asked")
                .with("count", Named::Count(binders.len() as u64)),
        ));
    }
    Ok(filled)
}

/// As `arrange`, where every binder must have an entry.
fn arrange_all<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: Option<Children<'s>>,
    binders: &[Option<String>],
) -> Elab<Vec<Node>> {
    let filled = arrange(check, node, entries, binders)?;
    let count = filled.len();
    filled
        .into_iter()
        .collect::<Option<Vec<Node>>>()
        .ok_or_else(|| {
            check.run_mut().error(
                Code::WrongNumberOfArguments,
                at_node(node),
                Message::new("fewer entries than binders: {count} are asked")
                    .with("count", Named::Count(count as u64)),
            )
        })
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
    let mut postfixes = postfixes.map(|node| statement.postfix(node)).peekable();
    let (mut term, mut type_) = infer(check, primary)?;
    while let Some(postfix) = postfixes.next() {
        let (name, entries) = match postfix {
            Postfix::Call(entries) => {
                (term, type_) = call(check, node, term, type_, entries)?;
                continue;
            }
            Postfix::Field(name) => {
                let entries = postfixes.next_if(|next| matches!(next, Postfix::Call(_)));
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
        term = construct(check, node, type_, name, entries)?;
    }
    Ok((term, type_))
}

/// The rule of a call, over the entries of the source.
fn call<'s>(
    check: &mut Ck<'s>,
    node: Node,
    function: Term,
    function_type: Value<Unknown>,
    entries: Children<'s>,
) -> Elab<(Term, Value<Unknown>)> {
    if let Form::Function { .. } = check.run().builder.form(function) {
        // The kernel types a function against a type and never infers one.
        return Err(not_read(
            check,
            node,
            "a call of a function written in place",
        ));
    }
    let binders = check.binder_names(function_type)?;
    let arguments = arrange_all(check, node, Some(entries), &binders)?;
    let written = check.run().written_terms.len();
    let result = check.call(
        function_type,
        arguments.len(),
        |check, position, expected| {
            let term = check_against(check, arguments[position], expected)?;
            let run = check.run_mut();
            run.written_terms.push(term);
            let environment = run.environment;
            Ok::<_, Stop>(check.argument(term, environment)?)
        },
    )?;
    let run = check.run_mut();
    let terms = run.written_terms.split_off(written);
    Ok((run.builder.application(function, &terms), result))
}

/// The type a constructor is asked of, where a former stands before the
/// dot: the former as applied, or applied to unknowns for its parameters.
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
    let count = check.binder_names(type_)?.len();
    let written = check.run().written_terms.len();
    check.call(type_, count, |check, _, expected| {
        let (term, value) = unknown(check, expected, former)?;
        check.run_mut().written_terms.push(term);
        Ok::<_, Stop>(value)
    })?;
    let run = check.run_mut();
    let terms = run.written_terms.split_off(written);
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
    name: Option<Token>,
    entries: Option<Children<'s>>,
) -> Elab<Term> {
    let statement = check.run().statement;
    let written = name.map(|name| statement.token_text(name));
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
    let Some(constructor) = constructors
        .iter()
        .find(|constructor| constructor.name.as_deref() == written)
    else {
        return Err(unknown_constructor(check, node, written, &constructors));
    };

    let run = check.run_mut();
    let (target, site) = match mentioned.block {
        None => (Target::Own(constructor.member), None),
        Some(block) => (
            run.import(block, constructor.member),
            Some(run.builder.site()),
        ),
    };
    let head = run.builder.mention(target, site);
    let declared = check.mention_type(target, site)?;
    let weak = check.weak_head(declared)?;
    let (Shape::FunctionType, _) = check.shape(weak)? else {
        arrange_all(check, node, entries, &[])?;
        fits(check, declared, expected, at_node(node))?;
        return Ok(head);
    };
    let count = parameters.map_or(0, luminus_kernel::Arguments::count);
    let binders = check.binder_names(declared)?;
    let fields = arrange_all(check, node, entries, binders.get(count..).unwrap_or(&[]))?;
    let written_terms = check.run().written_terms.len();
    let result = check.call(
        declared,
        count + fields.len(),
        |check, position, expected| match parameters.filter(|_| position < count) {
            Some(parameters) => {
                let value = check.argument_at(parameters, position)?;
                let term = write_back(check, value)?;
                check.run_mut().written_terms.push(term);
                Ok::<_, Stop>(value)
            }
            None => {
                let term = check_against(check, fields[position - count], expected)?;
                let run = check.run_mut();
                run.written_terms.push(term);
                let environment = run.environment;
                Ok(check.argument(term, environment)?)
            }
        },
    )?;
    fits(check, result, expected, at_node(node))?;
    let run = check.run_mut();
    let terms = run.written_terms.split_off(written_terms);
    Ok(run.builder.application(head, &terms))
}

fn unknown_constructor(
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

/// The mark, the name and the type of a binder of the source.
fn binder_parts<'s>(check: &mut Ck<'s>, binder: Node) -> Elab<(Option<Class>, &'s str, Node)> {
    let statement = check.run().statement;
    let BinderForm::Binder {
        name,
        declared_type,
        default: None,
    } = statement.binder(binder)
    else {
        return Err(not_read(check, binder, "this binder"));
    };
    let (mark, type_node) = match statement.expression(declared_type) {
        Expression::Marked {
            mark: Some(mark),
            constant: false,
            operand,
        } if !matches!(statement.expression(operand), Expression::Sort) => {
            (Some(class_of(mark)), operand)
        }
        _ => (None, declared_type),
    };
    Ok((mark, statement.token_text(name), type_node))
}

/// The rule of a function type over the binders of the source, with what
/// gives the result: the term, and the type it has, which is a sort. The
/// scope is left as it was found.
pub(crate) fn binders_to<'s>(
    check: &mut Ck<'s>,
    kind: Kind,
    binders: &[Node],
    result: impl FnOnce(&mut Ck<'s>) -> Elab<(Term, Value<Unknown>)>,
) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    let written = run.written_binders.len();
    let type_ = check.function_type(
        environment,
        binders.len(),
        |check, position, inside| {
            check.run_mut().environment = inside;
            let (mark, name, type_node) = binder_parts(check, binders[position])?;
            let (type_term, sort) = infer(check, type_node)?;
            let type_value = check.evaluate(type_term, inside)?;
            let run = check.run_mut();
            let variable = run.builder.bind();
            let name = run.builder.name(name);
            run.written_binders.push((
                variable,
                Binder {
                    type_: type_term,
                    name: Some(name),
                    mark,
                    default: Default::Written,
                },
            ));
            Ok::<_, Stop>((sort, type_value))
        },
        |check, position, local| {
            let statement = check.run().statement;
            let name = match statement.binder(binders[position]) {
                BinderForm::Binder { name, .. } => Some(statement.token_text(name)),
                _ => None,
            };
            check.run_mut().enter(name, local);
        },
        |check, inside| {
            check.run_mut().environment = inside;
            let (term, sort) = result(check)?;
            check.run_mut().written_terms.push(term);
            Ok(sort)
        },
    )?;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    let result = run.written_terms.pop().expect("the result was written");
    let binders = run.written_binders.split_off(written);
    Ok((run.builder.function_type(kind, &binders, result), type_))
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
        result: Some(result),
        body,
        ..
    } = statement.expression(node)
    else {
        return Err(not_read(check, node, "a function with no result"));
    };
    let kind = match mark {
        Some(Mark::Ghost) => Kind::Erased,
        Some(Mark::Tracked) => Kind::Tracked,
        _ => Kind::Runs,
    };
    let binders: Vec<Node> = binders.collect();
    let (type_term, sort) = binders_to(check, kind, &binders, |check| infer(check, result))?;
    let Some(body) = body else {
        return Ok(Written {
            term: type_term,
            type_: sort,
            type_term: None,
        });
    };
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    let type_ = check.evaluate(type_term, environment)?;
    if let Some(declare) = declare {
        declare(check, type_term)?;
    } else {
        check.run_mut().self_value = None;
    }
    let written = check.run().written_binders.len();
    let body = check.function(
        type_,
        kind,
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
            let name = match run.statement.binder(binders[position]) {
                BinderForm::Binder { name, .. } => Some(run.statement.token_text(name)),
                _ => None,
            };
            run.enter(name, local);
            Ok::<_, Stop>((mark, expected))
        },
        |check, inside, result| {
            check.run_mut().environment = inside;
            check_against(check, body, result)
        },
    )?;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    let binders = run.written_binders.split_off(written);
    Ok(Written {
        term: run.builder.function(kind, &binders, body),
        type_,
        type_term: Some(type_term),
    })
}

/// A lambda: the rule of a function against the type expected, which
/// gives the types of its binders.
fn lambda<'s>(
    check: &mut Ck<'s>,
    parameters: Children<'s>,
    body: Node,
    expected: Value<Unknown>,
) -> Elab<Term> {
    let statement = check.run().statement;
    let mut names = Vec::new();
    for parameter in parameters {
        let pattern = statement.entry(parameter).value;
        names.push(match statement.pattern(pattern) {
            Pattern::Name(name) => Some(statement.token_text(name)),
            Pattern::Hole => None,
            _ => {
                return Err(not_read(
                    check,
                    pattern,
                    "a pattern as a binder of a lambda",
                ));
            }
        });
    }
    let kind = check
        .telescope(expected)
        .map_or(Kind::Runs, |telescope| telescope.kind());
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    let written = run.written_binders.len();
    let body = check.function(
        expected,
        kind,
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
            run.enter(names[position], local);
            Ok::<_, Stop>((mark, expected))
        },
        |check, inside, result| {
            let run = check.run_mut();
            run.environment = inside;
            run.self_value = None;
            check_against(check, body, result)
        },
    )?;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    let binders = run.written_binders.split_off(written);
    Ok(run.builder.function(kind, &binders, body))
}

/// One row of a `match`, for a constructor: the names of its fields, and
/// its body.
#[derive(Clone)]
struct Row<'s> {
    /// The entries of the pattern; none for a row that takes any value.
    fields: Option<Option<Children<'s>>>,
    pattern: Node,
    body: Node,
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
    let statement = check.run().statement;
    let (scrutinee_term, scrutinee_type) = infer(check, scrutinee)?;
    let environment = check.run().environment;
    let scrutinee_value = check.argument(scrutinee_term, environment)?;

    let weak = check.weak_head(scrutinee_type)?;
    let constructors = match check.shape(weak)? {
        (Shape::Rigid(mentioned, _), _) => check
            .run()
            .constructors(mentioned.block, mentioned.member)
            .map(<[Constructor]>::to_vec),
        (Shape::Unknown { unknown, .. }, _) => {
            return Err(Stop::Refusal(Refusal::Stuck(unknown)));
        }
        _ => None,
    };
    let Some(constructors) = constructors else {
        return Err(check.run_mut().error(
            Code::MatchOnTypeWithoutConstructors,
            at_node(scrutinee),
            Message::new(""),
        ));
    };

    // The row of each constructor: the first that names it, or the first
    // that takes any value.
    let mut rows: Vec<Option<Row<'s>>> = vec![None; constructors.len()];
    let mut any: Option<Row<'s>> = None;
    for branch in branches {
        let Some(branch) = statement.branch(branch) else {
            continue;
        };
        let (name, fields) = match statement.pattern(branch.pattern) {
            Pattern::Constructor { name, fields } => (Some(statement.token_text(name)), fields),
            Pattern::UnnamedConstructor { fields } => (None, Some(fields)),
            Pattern::Hole => {
                any.get_or_insert(Row {
                    fields: None,
                    pattern: branch.pattern,
                    body: branch.body,
                });
                continue;
            }
            _ => return Err(not_read(check, branch.pattern, "this pattern")),
        };
        let Some(number) = constructors
            .iter()
            .position(|constructor| constructor.name.as_deref() == name)
        else {
            return Err(unknown_constructor(
                check,
                branch.pattern,
                name,
                &constructors,
            ));
        };
        rows[number].get_or_insert(Row {
            fields: Some(fields),
            pattern: branch.pattern,
            body: branch.body,
        });
    }
    let mut complete = Vec::with_capacity(rows.len());
    for (row, constructor) in rows.into_iter().zip(&constructors) {
        match row.or_else(|| any.clone()) {
            Some(row) => complete.push(row),
            None => {
                return Err(check.run_mut().error(
                    Code::ConstructorHasNoBranch,
                    at_node(node),
                    Message::new("`.{name}` has no branch")
                        .with("name", text(constructor.name.as_deref().unwrap_or(""))),
                ));
            }
        }
    }

    let variable = check.run_mut().builder.bind();
    let motive = write_back(check, expected)?;
    let run = check.run_mut();
    let motive = run.builder.branch(&[(variable, None)], motive);
    let depth = run.scope.len();
    let written = run.written_branches.len();
    check.eliminate(
        scrutinee_type,
        scrutinee_value,
        environment,
        complete.len(),
        |_, _, _| Ok::<_, Stop>(Value::Sort(None)),
        |_, _| Ok(expected),
        |check, number, telescope| {
            let binders = match telescope {
                Some(telescope) => {
                    let all = check.telescope_names(telescope)?;
                    all[telescope.given() as usize..].to_vec()
                }
                None => Vec::new(),
            };
            let row = &complete[number];
            let fields = match row.fields {
                Some(fields) => arrange(check, row.pattern, fields, &binders)?,
                None => vec![None; binders.len()],
            };
            let statement = check.run().statement;
            for field in &fields {
                let name = match field.map(|field| statement.pattern(field)) {
                    None | Some(Pattern::Hole) => None,
                    Some(Pattern::Name(name)) => Some(statement.token_text(name)),
                    Some(_) => {
                        return Err(not_read(check, row.pattern, "a pattern inside a pattern"));
                    }
                };
                check.run_mut().written_names.push(name);
            }
            Ok(fields.len())
        },
        |check, number, inside, fields, expected| {
            let run = check.run_mut();
            run.environment = inside;
            let names = run
                .written_names
                .split_off(run.written_names.len() - fields.len());
            let mut bound = Vec::with_capacity(fields.len());
            for (name, field) in names.iter().zip(fields) {
                let variable = run.builder.bind();
                let written = name.map(|name| run.builder.name(name));
                bound.push((variable, written));
                run.enter(*name, *field);
            }
            let body = check_against(check, complete[number].body, expected)?;
            let run = check.run_mut();
            run.leave(depth);
            run.environment = environment;
            let branch = run.builder.branch(&bound, body);
            run.written_branches.push(Some(branch));
            Ok(())
        },
    )?;
    let run = check.run_mut();
    let branches = run.written_branches.split_off(written);
    Ok(run.builder.match_(scrutinee_term, motive, &branches))
}
