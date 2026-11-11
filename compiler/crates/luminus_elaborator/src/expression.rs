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
//! The walk says where each node stands (`Check::at`) before the rule
//! that reads it, and announces as a subject what it walks before the
//! rule that takes it: the function of a call, a value a field is read
//! of, a scrutinee, a value a pattern opens. The rules count the uses
//! from that (`luminus_kernel`, `count.rs`), and `usage.rs` writes what
//! they refuse.
//!
//! Time: one visit for each node, each O(1) beside the rule it asks and,
//! where a type is written back, its quote. The walk nests on the stack
//! as the source nests, within the bound of the check, and not as the
//! statements of a block follow one another.

use luminus_diagnostics::{Code, Message, Value as Named};
use std::cell::Cell;

use luminus_kernel::{Refusal, Sequence, Shape, Subject, Value};
use luminus_syntax::{
    BinderForm, Children, Expression, Mark, Node, Pattern, Postfix, StatementForm, Token,
};
use luminus_terms::{
    Binder, Bound, Class, Default, Form, Kind, Member, Name, Read, Target, Term, Unknown, Variable,
};

use crate::elaboration::{Ck, Elab, Stop, blame, node as at_node, token as at_token};
use crate::names::Constructor;
use crate::quote::{Escape, Target as QuoteTarget, quote, quote_naming};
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
    quote(check, value, QuoteTarget::Here).map_err(escaped)
}

fn escaped(escape: Escape) -> Stop {
    match escape {
        Escape::Waits(unknown) => Stop::Refusal(Refusal::Stuck(unknown)),
        Escape::Wrong(wrong) => wrong.into(),
        Escape::OutOfScope | Escape::Occurs => luminus_kernel::Wrong::Malformed.into(),
    }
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

/// Says where what is walked next stands, for the count of uses.
fn stand_at(check: &mut Ck<'_>, at: crate::names::At) {
    let place = check.run().place(at);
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

/// The term of an expression that is a type, and the type as a value.
pub(crate) fn type_<'s>(check: &mut Ck<'s>, node: Node) -> Elab<(Term, Value<Unknown>)> {
    let (term, sort) = infer(check, node)?;
    check
        .is_sort(sort)
        .map_err(|refusal| blame(check, refusal.into(), at_node(node)))?;
    let environment = check.run().environment;
    Ok((term, check.evaluate(term, environment)?))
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
            (Some(_), _) => Err(check.run_mut().error(
                Code::MarkDoesNotFit,
                at_node(node),
                Message::new(
                    "a mark that changes a class stands at the head of the type of a binder or of a field of a result tuple",
                ),
            )),
            _ => Err(not_read(check, node, "`constant` here")),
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
        Expression::Block { items, has_value } => block(check, node, items, has_value, None),
        Expression::TupleType { binders } => {
            let binders: Vec<Node> = binders.collect();
            tuple_type(check, &binders)
        }
        Expression::Tuple { entries } => tuple_of_its_fields(check, node, entries),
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
            Ok(block(check, node, items, has_value, Some(expected))?.0)
        }
        Expression::Tuple { entries } => tuple(check, node, entries, expected),
        _ => {
            let (term, found) = infer(check, node)?;
            let sorts = (check.weak_head(found)?, check.weak_head(expected)?);
            if let (Value::Sort(_), Value::Sort(_)) = sorts {
                // A type belongs to a marked sort by its class.
                stand_at(check, at_node(node));
                check.has_type(found, expected, |check| {
                    let environment = check.run().environment;
                    Ok::<_, Stop>(check.evaluate(term, environment)?)
                })?;
            } else {
                fits(check, found, expected, at_node(node))?;
            }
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
        return Ok((term, check.mention_local(local)));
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
fn arrange(
    check: &mut Ck<'_>,
    node: Node,
    entries: impl Iterator<Item = Node>,
    binders: &[Option<String>],
) -> Elab<Vec<Option<Node>>> {
    let statement = check.run().statement;
    let mut filled: Vec<Option<Node>> = vec![None; binders.len()];
    let mut by_position = Vec::new();
    for entry in entries {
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
    let filled = arrange(check, node, entries.into_iter().flatten(), binders)?;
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
    let postfixes: Vec<Postfix<'s>> = postfixes.map(|node| statement.postfix(node)).collect();
    // What stands before each postfix is the subject of its rule: the
    // outermost is announced first, so that each holds those inside it.
    let mut subjects: Vec<Subject> = postfixes.iter().map(|_| check.subject()).collect();
    let mut postfixes = postfixes.into_iter().peekable();
    let (mut term, mut type_) = infer(check, primary)?;
    while let Some(postfix) = postfixes.next() {
        let subject = subjects.pop().expect("one subject for each postfix");
        let (name, entries) = match postfix {
            Postfix::Call(entries) => {
                (term, type_) = call(check, node, term, type_, &subject, entries)?;
                continue;
            }
            Postfix::Field(name) if !stands_for_a_type(check, term, type_)? => {
                (term, type_) = project(check, term, type_, &subject, name)?;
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
        term = construct(check, node, type_, name, entries)?;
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
    let level = writing.bind_term(check, term, type_)?;
    let name = check.run_mut().builder.at(level);
    Ok(writing.finish(check, depth, environment, name))
}

/// Whether what stands before a dot is a type, so that the dot names a
/// constructor of it: its type is a sort, or it is the former of a `type`.
/// Anything else is a value, and the dot reads a field of it.
fn stands_for_a_type(check: &mut Ck<'_>, term: Term, type_: Value<Unknown>) -> Elab<bool> {
    let weak_type = check.weak_head(type_)?;
    if let (Shape::Sort(_), _) = check.shape(weak_type)? {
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

/// The names of the fields of a record type; none where the type is no
/// record.
fn field_names(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Elab<Option<(luminus_kernel::Fields, Vec<Option<String>>)>> {
    let Some(fields) = check.fields(type_)? else {
        let weak = check.weak_head(type_)?;
        if let (Shape::Unknown { unknown, .. }, _) = check.shape(weak)? {
            return Err(Stop::Refusal(Refusal::Stuck(unknown)));
        }
        return Ok(None);
    };
    let names = match &fields.telescope {
        Some(telescope) => {
            let all = check.telescope_names(telescope)?;
            all[telescope.given() as usize..].to_vec()
        }
        None => Vec::new(),
    };
    Ok(Some((fields, names)))
}

/// The rule of a projection, for the field of a name.
fn project(
    check: &mut Ck<'_>,
    term: Term,
    type_: Value<Unknown>,
    subject: &Subject,
    name: Token,
) -> Elab<(Term, Value<Unknown>)> {
    let written = check.run().statement.token_text(name);
    let position = field_names(check, type_)?.and_then(|(_, names)| {
        names
            .iter()
            .position(|field| field.as_deref() == Some(written))
    });
    let Some(position) = position else {
        return Err(check.run_mut().error(
            Code::NoSuchField,
            at_token(name),
            Message::new("this value has no field `{name}`").with("name", text(written)),
        ));
    };
    let term = with_its_type(check, term, type_)?;
    let environment = check.run().environment;
    let value = check.argument(term, environment)?;
    let (field_type, _) = check.projection(type_, value, subject, position as u32)?;
    let projected = check.run_mut().builder.projection(term, position as u32);
    Ok((projected, field_type))
}

/// The rule of a call, over the entries of the source.
fn call<'s>(
    check: &mut Ck<'s>,
    node: Node,
    function: Term,
    function_type: Value<Unknown>,
    subject: &Subject,
    entries: Children<'s>,
) -> Elab<(Term, Value<Unknown>)> {
    let binders = check.binder_names(function_type)?;
    let arguments = arrange_all(check, node, Some(entries), &binders)?;
    let written = check.run().written_terms.len();
    let environment = check.run().environment;
    let called = check.argument(function, environment)?;
    stand_at(check, at_node(node));
    let result = check.call(
        called,
        function_type,
        subject,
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
    let subject = check.subject();
    check.call(value, type_, &subject, count, |check, _, expected| {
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
    let subject = check.subject();
    let environment = check.run().environment;
    let built = check.argument(head, environment)?;
    let result = check.call(
        built,
        declared,
        &subject,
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
    let (mark, type_node) = marked_type(check, declared_type);
    Ok((mark, statement.token_text(name), type_node))
}

/// The mark and the type of a type written with a mark at its head.
fn marked_type(check: &Ck<'_>, declared_type: Node) -> (Option<Class>, Node) {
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

/// One binder of the source, for the rule of a function type or of a
/// tuple type: its type is written and the binder opened.
fn write_binder<'s>(
    check: &mut Ck<'s>,
    binder: Node,
    inside: luminus_kernel::Environment,
) -> Elab<MarkSortAndType> {
    check.run_mut().environment = inside;
    let (mark, name, type_node) = binder_parts(check, binder)?;
    let (type_term, sort) = infer(check, type_node)?;
    let type_value = check.evaluate(type_term, inside)?;
    if let BinderForm::Binder { declared_type, .. } = check.run().statement.binder(binder) {
        // What the rule says of the mark is said at the type as written.
        stand_at(check, at_node(declared_type));
    }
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
    Ok((mark, (sort, type_value)))
}

/// Brings the variable of a binder of the source into scope.
fn enter_binder(check: &mut Ck<'_>, binder: Node, local: Value<Unknown>) {
    let statement = check.run().statement;
    let name = match statement.binder(binder) {
        BinderForm::Binder { name, .. } => Some(statement.token_text(name)),
        _ => None,
    };
    check.run_mut().enter(name, local);
}

/// The rule of a function type over the binders of the source, with what
/// gives the result: the term, the type it has, which is a sort, and its
/// kind, the one `stated` or the one the rule finds. The scope is left as
/// it was found.
pub(crate) fn binders_to<'s>(
    check: &mut Ck<'s>,
    stated: Option<Kind>,
    binders: &[Node],
    result: impl FnOnce(&mut Ck<'s>) -> Elab<(Term, Value<Unknown>)>,
) -> Elab<(Term, Value<Unknown>, Kind)> {
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    let written = run.written_binders.len();
    let (type_, kind) = check.function_type(
        environment,
        binders.len(),
        stated,
        |check, position, inside| write_binder(check, binders[position], inside),
        |check, position, local| enter_binder(check, binders[position], local),
        |check, inside| {
            check.run_mut().environment = inside;
            let (term, sort) = result(check)?;
            check.run_mut().written_terms.push(term);
            Ok::<_, Stop>((sort, check.evaluate(term, inside)?))
        },
    )?;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    let result = run.written_terms.pop().expect("the result was written");
    let binders = run.written_binders.split_off(written);
    Ok((
        run.builder.function_type(kind, &binders, result),
        type_,
        kind,
    ))
}

/// The rule of a tuple type over the binders of the source: the term, and
/// the type it has, which is a sort. The scope is left as it was found.
fn tuple_type(check: &mut Ck<'_>, binders: &[Node]) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let (depth, environment) = (run.scope.len(), run.environment);
    let written = run.written_binders.len();
    let type_ = check.tuple_type(
        environment,
        binders.len(),
        |check, position, inside| write_binder(check, binders[position], inside),
        |check, position, local| enter_binder(check, binders[position], local),
    )?;
    let run = check.run_mut();
    run.leave(depth);
    run.environment = environment;
    let binders = run.written_binders.split_off(written);
    Ok((run.builder.tuple_type(&binders), type_))
}

/// The rule of a tuple over the entries of the source, against the tuple
/// type expected.
fn tuple<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: Children<'s>,
    expected: Value<Unknown>,
) -> Elab<Term> {
    let weak = check.weak_head(expected)?;
    let names = match check.shape(weak)? {
        (Shape::TupleType, weak) => {
            let telescope = check.open(weak)?;
            check.telescope_names(&telescope)?
        }
        (Shape::Unknown { .. }, _) => {
            let (term, found) = tuple_of_its_fields(check, node, entries)?;
            fits(check, found, expected, at_node(node))?;
            return Ok(term);
        }
        _ => return Err(luminus_kernel::Wrong::TupleUnexpected.into()),
    };
    let fields = arrange_all(check, node, Some(entries), &names)?;
    let written = check.run().written_terms.len();
    check.tuple(expected, fields.len(), |check, position, expected| {
        let term = check_against(check, fields[position], expected)?;
        let run = check.run_mut();
        run.written_terms.push(term);
        let environment = run.environment;
        Ok::<_, Stop>(check.argument(term, environment)?)
    })?;
    let run = check.run_mut();
    let terms = run.written_terms.split_off(written);
    Ok(run.builder.tuple(&terms))
}

/// A tuple with no type to take: it makes its own from its fields, each
/// `name = e` or a bare local. A field's type is the type of its value,
/// and where that type names a local an earlier field holds bare, it
/// names that field (`language/syntax.md`, Tuple types). O(the fields and
/// the types written).
fn tuple_of_its_fields<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: Children<'s>,
) -> Elab<(Term, Value<Unknown>)> {
    let statement = check.run().statement;
    let environment = check.run().environment;
    // The name, the term, the type and the value of each field, and the
    // local it holds bare.
    type Field<'s> = (
        &'s str,
        Term,
        Value<Unknown>,
        Value<Unknown>,
        Option<luminus_kernel::Local<Unknown>>,
    );
    let mut fields: Vec<Field<'s>> = Vec::new();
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
        let (term, type_) = infer(check, form.value)?;
        let value = check.argument(term, environment)?;
        let held = match (bare, check.force(value)?) {
            (Some(_), Value::Local(local)) => Some(local),
            _ => None,
        };
        fields.push((statement.token_text(name), term, type_, value, held));
    }
    let run = check.run_mut();
    let depth = run.scope.len();
    let written = run.written_binders.len();
    // A local that two fields hold is named by the first, and the type
    // then states that the two are equal, which it cannot yet.
    let twice: Vec<_> = fields
        .iter()
        .enumerate()
        .filter_map(|(position, field)| {
            let held = field.4?;
            fields[..position]
                .iter()
                .any(|earlier| earlier.4 == Some(held))
                .then_some(held)
        })
        .collect();
    let naming = std::cell::RefCell::new(Vec::new());
    let mut named = Vec::new();
    let sort = check.tuple_type(
        environment,
        fields.len(),
        |check, position, inside| {
            check.run_mut().environment = inside;
            let (name, _, type_, _, _) = fields[position];
            let type_term = quote_naming(
                check,
                type_,
                QuoteTarget::Here,
                &naming.borrow(),
                &mut named,
            )
            .map_err(escaped)?;
            if named.iter().any(|local| twice.contains(local)) {
                return Err(not_read(
                    check,
                    node,
                    "a tuple with no type to take whose type names a local that two fields hold",
                ));
            }
            let type_value = check.evaluate(type_term, inside)?;
            let run = check.run_mut();
            let variable = run.builder.bind();
            let name = run.builder.name(name);
            run.written_binders.push((
                variable,
                Binder {
                    type_: type_term,
                    name: Some(name),
                    mark: None,
                    default: Default::Written,
                },
            ));
            Ok::<_, Stop>((None, (Value::Sort(None), type_value)))
        },
        |check, position, local| {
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
    check.tuple(type_, fields.len(), |check, position, expected| {
        let (_, _, found, value, _) = fields[position];
        fits(check, found, expected, at_node(node))?;
        Ok::<_, Stop>(value)
    })?;
    let terms: Vec<Term> = fields.iter().map(|field| field.1).collect();
    Ok((check.run_mut().builder.tuple(&terms), type_))
}

/// The statements of a block being written as one sequence, and the frame
/// of the kernel's sequence its names fill.
struct Writing<'s> {
    sequence: Sequence,
    /// How many names the frame still takes.
    left: usize,
    /// How many names the frame was opened for.
    capacity: usize,
    statements: Vec<Bound>,
    names: Vec<(Variable, Option<Name>)>,
    /// The names the statement in work bound, to refuse one bound twice.
    in_statement: Vec<&'s str>,
}

impl<'s> Writing<'s> {
    fn new(check: &mut Ck<'s>, names: usize) -> Self {
        let environment = check.run().environment;
        let capacity = names.max(1);
        Self {
            sequence: check.sequence(environment, capacity),
            left: capacity,
            capacity,
            statements: Vec::new(),
            names: Vec::new(),
            in_statement: Vec::new(),
        }
    }

    /// Makes room for `names` more names: where the frame has none left,
    /// a frame twice as large goes on inside it.
    fn reserve(&mut self, check: &mut Ck<'s>, names: usize) {
        if self.left < names {
            self.capacity = (2 * self.capacity).max(names);
            self.sequence = check.sequence(self.sequence.inside(), self.capacity);
            self.left = self.capacity;
        }
        self.left -= names;
    }

    /// A statement with no name that binds a term already written, of
    /// the type found for it. The answer is the level of its binder.
    fn bind_term(&mut self, check: &mut Ck<'s>, term: Term, type_: Value<Unknown>) -> Elab<u32> {
        self.reserve(check, 1);
        let type_term = write_back(check, type_)?;
        let binding = check.bind_statement(
            &mut self.sequence,
            None,
            |_, _| Ok::<_, Stop>(Some((Value::Sort(None), type_))),
            |check, inside, _| Ok((check.argument(term, inside)?, type_)),
        )?;
        self.statements.push(Bound::Bind {
            type_: type_term,
            mark: None,
            value: term,
        });
        self.name(check, None, binding)
    }

    /// Brings a name the rule of a statement bound into scope, and opens
    /// its binder. The answer is the level of the binder, by which it is
    /// mentioned.
    fn name(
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

    /// The sequence of the statements over a result, and the scope as it
    /// was at `depth`.
    fn finish(
        self,
        check: &mut Ck<'s>,
        depth: usize,
        environment: luminus_kernel::Environment,
        result: Term,
    ) -> Term {
        let run = check.run_mut();
        run.leave(depth);
        run.environment = environment;
        run.builder.sequence(&self.statements, &self.names, result)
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
    let result = |check: &mut Ck<'s>| block_value(check, node, value, expected);
    if items.is_empty() {
        return result(check);
    }
    let run = check.run();
    let (depth, environment) = (run.scope.len(), run.environment);
    let mut writing = Writing::new(check, items.len());
    for item in items {
        writing.in_statement.clear();
        statement(check, &mut writing, item).map_err(|stop| blame(check, stop, at_node(item)))?;
    }
    let (term, type_) = result(check)?;
    Ok((writing.finish(check, depth, environment, term), type_))
}

/// The term and the type of what a block ends in: its value, or nothing
/// where it has none (`language/syntax.md`, Blocks). A block with no value
/// stands only where nothing is expected, and one with a value stands
/// there only where its value gives nothing itself.
fn block_value(
    check: &mut Ck<'_>,
    node: Node,
    value: Option<Node>,
    expected: Option<Value<Unknown>>,
) -> Elab<(Term, Value<Unknown>)> {
    let nothing_expected = match expected {
        Some(expected) => check.gives_nothing(expected),
        None => Ok(false),
    };
    match (value, expected) {
        (Some(value), Some(expected)) => {
            if let Ok(true) = nothing_expected {
                let (term, found) = infer(check, value)?;
                if let Ok(false) = check.gives_nothing(found) {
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
        (None, expected) => {
            let (term, nothing) = nothing(check)?;
            match (expected, nothing_expected) {
                (None, _) => return Ok((term, nothing)),
                (Some(_), Ok(true)) => {}
                (Some(_), Ok(false)) => {
                    return Err(check.run_mut().error(
                        Code::BlockHasNoValue,
                        at_node(node),
                        Message::new(""),
                    ));
                }
                (Some(expected), Err(_)) => fits(check, nothing, expected, at_node(node))?,
            }
            Ok((term, expected.unwrap_or(nothing)))
        }
    }
}

/// The value that holds nothing and its type, the tuple type of no field:
/// what a block with no value and a function with no `->` give.
fn nothing(check: &mut Ck<'_>) -> Elab<(Term, Value<Unknown>)> {
    let run = check.run_mut();
    let (term, type_term) = (run.builder.tuple(&[]), run.builder.tuple_type(&[]));
    let environment = run.environment;
    Ok((term, check.evaluate(type_term, environment)?))
}

/// One statement of a block.
fn statement<'s>(check: &mut Ck<'s>, writing: &mut Writing<'s>, item: Node) -> Elab<()> {
    let source = check.run().statement;
    match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type,
            value,
            ..
        } => bind(check, writing, Some(name), declared_type, value).map(|_| ()),
        StatementForm::Expression(value) => bind(check, writing, None, None, value).map(|_| ()),
        StatementForm::Binding { exits: Some(_), .. } => {
            Err(not_read(check, item, "a binding with exits"))
        }
        StatementForm::Binding {
            pattern,
            value,
            exits: None,
        } => match source.pattern(pattern) {
            Pattern::Name(name) => bind(check, writing, Some(name), None, value).map(|_| ()),
            Pattern::Hole => bind(check, writing, None, None, value).map(|_| ()),
            Pattern::As {
                pattern: inner,
                name,
            } => {
                let (level, binding) = bind(check, writing, Some(name), None, value)?;
                open_name(check, writing, inner, level, binding)
            }
            _ => {
                let subject = check.subject();
                let (term, type_) = infer(check, value)?;
                let term = with_its_type(check, term, type_)?;
                let environment = check.run().environment;
                let value = check.argument(term, environment)?;
                open(check, writing, pattern, (term, type_, value), &subject)
            }
        },
        StatementForm::Write { .. } => Err(not_read(check, item, "a write")),
        _ => Err(not_read(check, item, "this statement in a block")),
    }
}

/// The rule of a statement that binds one name: its declared type and its
/// value against it, or its value and the type found for it written back.
/// The answer is the level of the name, and the binding.
fn bind<'s>(
    check: &mut Ck<'s>,
    writing: &mut Writing<'s>,
    name: Option<Token>,
    declared_type: Option<Node>,
    value: Node,
) -> Elab<(u32, Value<Unknown>)> {
    writing.reserve(check, 1);
    let (mark, declared_type) = match declared_type {
        Some(declared_type) => {
            let (mark, type_node) = marked_type(check, declared_type);
            (mark, Some(type_node))
        }
        None => (None, None),
    };
    let (type_term, value_term) = (Cell::new(None), Cell::new(None));
    let binding = check.bind_statement(
        &mut writing.sequence,
        mark,
        |check, inside| match declared_type {
            Some(type_node) => {
                let (term, sort) = infer(check, type_node)?;
                type_term.set(Some(term));
                Ok::<_, Stop>(Some((sort, check.evaluate(term, inside)?)))
            }
            None => Ok(None),
        },
        |check, inside, expected| {
            let (term, type_) = match expected {
                Some(expected) => (check_against(check, value, expected)?, expected),
                None => {
                    let (term, found) = infer(check, value)?;
                    if let (Some(name), Ok(true)) = (name, check.gives_nothing(found)) {
                        return Err(check.run_mut().error(
                            Code::BlockHasValue,
                            at_token(name),
                            Message::new("this gives no value to bind"),
                        ));
                    }
                    type_term.set(Some(write_back(check, found)?));
                    (term, found)
                }
            };
            value_term.set(Some(term));
            // The name is blamed where it is written.
            stand_at(check, name.map_or(at_node(value), at_token));
            Ok((check.argument(term, inside)?, type_))
        },
    )?;
    let (Some(type_), Some(value)) = (type_term.get(), value_term.get()) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    writing.statements.push(Bound::Bind { type_, mark, value });
    Ok((writing.name(check, name, binding)?, binding))
}

/// The rule of a statement that opens a value, for a pattern that takes a
/// tuple or a record apart: each field is a name of the sequence, and a
/// pattern inside the pattern opens its field in a statement of its own.
fn open<'s>(
    check: &mut Ck<'s>,
    writing: &mut Writing<'s>,
    pattern: Node,
    (value_term, value_type, value): (Term, Value<Unknown>, Value<Unknown>),
    subject: &Subject,
) -> Elab<()> {
    let statement = check.run().statement;
    // The name of the constructor the pattern writes, where it writes a
    // constructor, and its entries.
    let (constructor, entries) = match statement.pattern(pattern) {
        Pattern::Tuple { fields } => (None, Some(fields)),
        Pattern::UnnamedConstructor { fields } => (Some(None), Some(fields)),
        Pattern::Constructor { name, fields } => (Some(Some(name)), fields),
        Pattern::Alternatives(_) => return Err(not_read(check, pattern, "an or-pattern")),
        _ => return Err(not_read(check, pattern, "this pattern")),
    };
    let Some((fields, names)) = field_names(check, value_type)? else {
        return Err(match constructor {
            Some(_) => not_read(
                check,
                pattern,
                "a pattern in a binding on a type that is no record",
            ),
            None => check.run_mut().error(
                Code::TypeMismatch,
                at_node(pattern),
                Message::new("a tuple pattern takes a tuple apart, and this value is none"),
            ),
        });
    };
    match constructor {
        None if !fields.of_tuple => {
            return Err(check.run_mut().error(
                Code::TypeMismatch,
                at_node(pattern),
                Message::new("a record is taken apart by its constructor: write `.(...)`"),
            ));
        }
        Some(written) => {
            let written = written.map(|name| statement.token_text(name));
            let weak = check.weak_head(value_type)?;
            let known = match check.shape(weak)? {
                (Shape::Rigid(mentioned, _), _) if !fields.of_tuple => check
                    .run()
                    .constructors(mentioned.block, mentioned.member)
                    .map(<[Constructor]>::to_vec)
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
            if !known
                .iter()
                .any(|constructor| constructor.name.as_deref() == written)
            {
                return Err(unknown_constructor(check, pattern, written, &known));
            }
        }
        None => {}
    }

    // The pattern of each field: `(name)` alone is the field of that
    // name, and the other entries go by name or by position.
    let entries: Vec<Node> = entries.into_iter().flatten().collect();
    let alone = match entries[..] {
        [entry] if constructor.is_none() && names.len() > 1 => {
            let form = statement.entry(entry);
            match (form.name, statement.pattern(form.value)) {
                (None, Pattern::Name(name)) => Some((name, form.value)),
                _ => None,
            }
        }
        _ => None,
    };
    let patterns = match alone {
        Some((name, field)) => {
            let written = statement.token_text(name);
            let position = names
                .iter()
                .position(|field| field.as_deref() == Some(written));
            let Some(position) = position else {
                return Err(check.run_mut().error(
                    Code::NoSuchField,
                    at_token(name),
                    Message::new("this value has no field `{name}`").with("name", text(written)),
                ));
            };
            let mut patterns = vec![None; names.len()];
            patterns[position] = Some(field);
            patterns
        }
        None => arrange(check, pattern, entries.into_iter(), &names)?,
    };

    writing.reserve(check, fields.count);
    let mut bindings = Vec::with_capacity(fields.count);
    stand_at(check, at_node(pattern));
    check.open_statement(
        &mut writing.sequence,
        value_type,
        value,
        subject,
        fields.count,
        |check, field, binding| {
            bindings.push(binding);
            // A field is blamed at its pattern, and at the whole where
            // it has none.
            stand_at(check, at_node(patterns[field].unwrap_or(pattern)));
        },
    )?;
    writing.statements.push(Bound::Open {
        value: value_term,
        count: fields.count as u32,
    });
    let mut inner = Vec::new();
    for (field, binding) in patterns.iter().zip(bindings) {
        let (name, inside) = match field.map(|field| (field, statement.pattern(field))) {
            None | Some((_, Pattern::Hole)) => (None, None),
            Some((_, Pattern::Name(name))) => (Some(name), None),
            Some((_, Pattern::As { pattern, name })) => (Some(name), Some(pattern)),
            Some((field, _)) => (None, Some(field)),
        };
        let level = writing.name(check, name, binding)?;
        if let Some(inside) = inside {
            inner.push((inside, level, binding));
        }
    }
    for (inside, level, binding) in inner {
        check.nested(|check| open_name(check, writing, inside, level, binding))?;
    }
    Ok(())
}

/// Opens a name of the sequence by a pattern: the name is mentioned where
/// the statement stands.
fn open_name<'s>(
    check: &mut Ck<'s>,
    writing: &mut Writing<'s>,
    pattern: Node,
    level: u32,
    binding: Value<Unknown>,
) -> Elab<()> {
    let Value::Local(local) = binding else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let subject = check.subject();
    stand_at(check, at_node(pattern));
    let type_ = check.mention_local(local);
    let term = check.run_mut().builder.at(level);
    open(check, writing, pattern, (term, type_, binding), &subject)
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
        _ => None,
    };
    let binders: Vec<Node> = binders.collect();
    let (type_term, sort, kind) =
        binders_to(check, stated, &binders, |check| match result {
            Some(result) => infer(check, result),
            // A function with no `->` gives nothing.
            None => {
                let builder = &mut check.run_mut().builder;
                Ok((builder.tuple_type(&[]), Value::Sort(None)))
            }
        })?;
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
            stand_at(check, at_node(binders[position]));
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
    let mut patterns = Vec::new();
    for parameter in parameters {
        let pattern = statement.entry(parameter).value;
        patterns.push(pattern);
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
            stand_at(check, at_node(patterns[position]));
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

/// A `match` on a value of a record, a tuple type or a `type` of one
/// constructor. Such a type has eta, so its value is taken apart by its
/// fields: the first branch is written as a sequence that opens the
/// scrutinee, then the body.
fn match_on_record<'s>(
    check: &mut Ck<'s>,
    node: Node,
    branches: Children<'s>,
    (term, type_, value): (Term, Value<Unknown>, Value<Unknown>),
    subject: &Subject,
    expected: Value<Unknown>,
) -> Elab<Term> {
    let statement = check.run().statement;
    let Some(branch) = branches
        .filter_map(|branch| statement.branch(branch))
        .next()
    else {
        return Err(check.run_mut().error(
            Code::ConstructorHasNoBranch,
            at_node(node),
            Message::new("the constructor of the type has no branch"),
        ));
    };
    let run = check.run();
    let (depth, environment) = (run.scope.len(), run.environment);
    let mut writing = Writing::new(check, 1);
    if let Pattern::Hole = statement.pattern(branch.pattern) {
        // The scrutinee is still a statement of what is written.
        writing.bind_term(check, term, type_)?;
    } else {
        open(
            check,
            &mut writing,
            branch.pattern,
            (term, type_, value),
            subject,
        )?;
    }
    let body = check_against(check, branch.body, expected)?;
    Ok(writing.finish(check, depth, environment, body))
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
    let subject = check.subject();
    let (scrutinee_term, scrutinee_type) = infer(check, scrutinee)?;
    let scrutinee_term = with_its_type(check, scrutinee_term, scrutinee_type)?;
    let environment = check.run().environment;
    let scrutinee_value = check.argument(scrutinee_term, environment)?;

    if field_names(check, scrutinee_type)?.is_some() {
        return match_on_record(
            check,
            node,
            branches,
            (scrutinee_term, scrutinee_type, scrutinee_value),
            &subject,
            expected,
        );
    }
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
    stand_at(check, at_node(scrutinee));
    check.eliminate(
        scrutinee_type,
        scrutinee_value,
        &subject,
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
                Some(fields) => {
                    arrange(check, row.pattern, fields.into_iter().flatten(), &binders)?
                }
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
            // The fields are blamed at the pattern that binds them.
            stand_at(check, at_node(row.pattern));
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
