//! An operand: a primary and what follows it. The fields, indices and
//! `.dereference` after a primary are a path, read as one place
//! (`place.rs`): `.pointer`, a call and the end of the operand each take
//! the place as it stands. A field path reads through any constructor a
//! field that is copied, and is LUS4022 for one used once (`taken_out`).
//! A step after the address of a constant is not built yet (LUS9004).
//!
//! Time: O(the postfixes), each walked once.

use crate::calls::call::call;
use crate::construction::constructors::{construct, former_applied};
use crate::front::bound_in_front::named;
use crate::names::self_with_closed;
use crate::places::place::{Place, Root};
use crate::walk::entries::{infer, not_built};
use crate::walk::root::Walking;
use crate::walk::steps::{Step, postpone};
use luminus_abstract_syntax::{Children, Name, Naming, Node, Postfix};
use luminus_checker_report::blame::text;
use luminus_checker_report::printer::constructor_field_signs;
use luminus_checker_state::checker::{Reading as _, Stopping, name as at_name, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::resolve::untyped;
use luminus_checker_tokens::call::called::Which;
use luminus_checker_tokens::call::checked::with_its_type;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::Stands;
use luminus_rules::CountReads;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::Read;
use luminus_rules::{Expected, Fresh, Subject, Typed, Value};

/// A primary and what follows it: calls, and a constructor after the type
/// that gives it. `result` is the type expected of the whole, which a
/// call that is the last postfix meets before its entries (`call`).
pub(crate) fn operand<'s>(
    check: &mut Walking<'s>,
    node: Node,
    primary: Node,
    postfixes: Children<'s>,
    (read, result): (crate::operators::operation::Read, Option<Expected>),
) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    if statement.expression(primary).constructor().is_some() {
        return Err(check.checker.error(
            Code::ConstructorWithoutType,
            at_node(node),
            Message::new(""),
        ));
    }
    let mut postfixes: Vec<Postfix<'s>> = postfixes.map(|node| statement.postfix(node)).collect();
    // The name the operand starts with, where its primary is one.
    let primary_name = statement.expression(primary).name();
    // The name of a loop in work stands only as a jump, at an end of
    // the loop (`path_end.rs`, `leave`).
    if let Some(head) = primary_name
        && crate::loops::in_work::loop_named(check, statement.text(head)).is_some()
    {
        let name = statement.text(head);
        return match crate::loops::jumps::comes_back(check, node, name, &postfixes)? {
            Some(called) => Ok(called),
            None => Err(crate::loops::jumps::misplaced_name(
                check.checker(),
                node,
                &postfixes,
            )),
        };
    }
    // A name that is a root or a module is the head of a path: the
    // fields after it are steps of the path, down to a member.
    let mut reached = None;
    if let Some(head) = primary_name {
        let fields: Vec<Name> = postfixes
            .iter()
            .map_while(|postfix| postfix.field())
            .collect();
        if let Some((stands, taken)) =
            luminus_checker_state::resolve::path(&mut check.checker, head, &fields)?
        {
            postfixes.drain(..taken);
            reached = Some(match stands {
                Stands::Member(block, member) => (block, *member),
                Stands::Module(_) => {
                    return Err(luminus_checker_state::resolve::no_value(
                        &mut check.checker,
                        node,
                    ));
                }
                Stands::Failed(failure) => {
                    let written = check.checker.here.statement().text(head);
                    return Err(untyped(&mut check.checker.here, written, Some(failure)));
                }
            });
        }
    }
    // What stands before each postfix is the subject of its rule: the
    // outermost is announced first, so that each holds those inside it.
    let mut subjects: Vec<Subject> = postfixes
        .iter()
        .map(|_| check.checker.rules.counting().subject())
        .collect();
    let mut postfixes = postfixes.into_iter().peekable();
    // A call of the function of an operation on its operands alone is
    // the operation (`called.rs`, `operation_called`).
    let callee = match (reached, primary_name) {
        (Some(reached), _) => Some(reached),
        (None, Some(name)) => {
            let written = check.checker.here.statement().text(name);
            luminus_checker_state::resolve::member_named(&check.checker, written)
        }
        (None, None) => None,
    };
    // A tuple pattern names the whole of what the call gives only where
    // nothing follows it.
    let read = match subjects.len() {
        1 => read,
        _ => crate::operators::operation::Read::Value,
    };
    // `decide(P)` where no `decide` is in scope (`decide.rs`).
    if let (None, Some(name), [only]) = (
        callee,
        primary_name,
        postfixes.clone().collect::<Vec<_>>().as_slice(),
    ) && let Some(entries) = only.call()
        && statement.text(name) == "decide"
        && matches!(
            luminus_checker_state::resolve::resolve(&check.checker, statement.text(name), false),
            luminus_checker_state::resolve::Resolved::Outside
        )
        && luminus_checker_state::resolve::bare(&check.checker.members, statement.text(name))
            .is_none()
    {
        let entries: Vec<Node> = entries.collect();
        if let [entry] = entries[..]
            && statement.entry(entry).name.is_none()
        {
            return crate::operators::decide::decided(check, node, statement.entry(entry).value);
        }
    }
    // A call of `alloca` where code runs is the cell of a local with an
    // address, with no name, bound in front of its statement: the root of
    // the path it heads (`cells.rs`, `frame_array`).
    let frame_array = match (callee, postfixes.peek().and_then(|next| next.call())) {
        (Some((block, member)), Some(entries))
            if crate::places::cells::is_frame_array(&mut check.checker, block, member) =>
        {
            postfixes.next();
            let subject = subjects.pop().expect("one subject for each postfix");
            let walk =
                crate::places::cells::frame_array_call(block, member, entries, node, Some(subject));
            Some(crate::places::cells::frame_array(check, node, None, walk)?)
        }
        _ => None,
    };
    let operation = match (callee, postfixes.peek().and_then(|next| next.call())) {
        _ if frame_array.is_some() => None,
        (Some((block, member)), Some(entries)) => {
            crate::operators::called::operation_called(check, node, block, member, entries, read)?
        }
        _ => None,
    };
    // A member a block bound by name stands only as a callee.
    // `Self` inside a `type` a block binds is applied to the locals it
    // closes over first.
    // So is the label of a `type` that closes over locals.
    let closed = match statement.expression(primary).named() {
        Some(Naming::SelfType) => check
            .statement_walk
            .self_closed()
            .cloned()
            .zip(check.checker.scope.self_type()),
        Some(Naming::SelfValue) => check
            .statement_walk
            .self_value_closed()
            .cloned()
            .zip(check.checker.scope.self_value()),
        Some(Naming::Name(name))
            if check.statement_walk.self_value_closed().is_some()
                && check
                    .statement_walk
                    .self_label()
                    .is_some_and(|(label, _)| label == statement.text(name))
                && check.checker.scope.find(statement.text(name)).is_none() =>
        {
            Some(self_with_closed(check)?).map(|(member, closed)| (closed, member))
        }
        Some(Naming::Name(name)) => crate::definitions::local::label(check, statement.text(name))
            .and_then(|label| label.closed.zip(Some(label.former))),
        None => None,
    };
    if let Some((closed, former)) = closed
        && let Some(entries) = postfixes.peek().and_then(|next| next.call())
    {
        postfixes.next();
        let subject = subjects.pop().expect("one subject for each postfix");
        let typed = crate::definitions::local::member_at(
            check,
            node,
            (former, &closed),
            Some(entries),
            subject,
        )?;
        if postfixes.peek().is_none() {
            return Ok(typed);
        }
        return Err(not_built(
            &mut check.checker,
            node,
            "this after `Self`",
            "syntax.md#inductive-types",
        ));
    }
    let local = primary_name.and_then(|name| {
        let written = statement.text(name);
        crate::definitions::local::find(check, written).map(|_| (name, written))
    });
    // A constant that a step or `.pointer` follows is the root of a place
    // in read-only static data (`language/values.md`, The address of a
    // constant).
    let constant = match primary_name {
        Some(name)
            if reached.is_none()
                && frame_array.is_none()
                && operation.is_none()
                && postfixes
                    .peek()
                    .is_some_and(|next| next.of_place().is_some()) =>
        {
            let written = statement.text(name);
            match luminus_checker_unification::heads::local_of(&check.checker.scope, written) {
                Some((local, _)) if check.checker.rules.is_constant(local) => {
                    Some(check.typing().variable(Fresh::NEW, local)?)
                }
                Some(_) => None,
                None => match luminus_checker_state::resolve::member_named(&check.checker, written)
                {
                    Some((block, member)) if local.is_none() => Some(
                        luminus_checker_state::resolve::member(&mut check.checker, block, member)?,
                    ),
                    _ => None,
                },
            }
        }
        Some(_) | None => None,
    };
    // A local of the scope that a step or `.pointer` follows is the root
    // of a place (`place.rs`).
    let head = match primary_name {
        Some(name)
            if local.is_none()
                && reached.is_none()
                && frame_array.is_none()
                && operation.is_none()
                && postfixes
                    .peek()
                    .is_some_and(|next| next.of_place().is_some()) =>
        {
            match luminus_checker_unification::heads::local_of(
                &check.checker.scope,
                statement.text(name),
            ) {
                Some((local, _)) => Some(local),
                _ => None,
            }
        }
        Some(_) | None => None,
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
            luminus_checker_state::resolve::member(&mut check.checker, block, member)?,
        ),
        (None, None, None, Some((name, written))) => {
            Root::Value(match postfixes.peek().and_then(|next| next.call()) {
                Some(entries) => {
                    postfixes.next();
                    let subject = subjects.pop().expect("one subject for each postfix");
                    crate::definitions::local::called(check, node, written, Some(entries), subject)?
                }
                // A `type` stands alone for the type at the locals it closes
                // over.
                _ if crate::definitions::local::find(check, written)
                    .is_some_and(|local| local.former) =>
                {
                    let subject = check.checker.rules.counting().subject();
                    crate::definitions::local::called(check, node, written, None, subject)?
                }
                _ => {
                    return Err(crate::definitions::local::not_called(
                        &mut check.checker,
                        name,
                    ));
                }
            })
        }
        (None, None, None, None) => Root::Value(infer(check, primary)?),
    };
    let mut root = root;
    let mut steps = Vec::new();
    while let Some(postfix) = postfixes.next() {
        let subject = subjects.pop().expect("one subject for each postfix");
        if let Some(step) = postfix.step() {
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
                    crate::places::place::address_or_named(check, node, place)
                };
                before_the_postfix(check, (node, primary), place, None, read)?.0
            }
            Postfix::Call(entries) => {
                let read = |check: &mut Walking<'s>, place| {
                    crate::places::place::read_or_named(check, node, place)
                };
                match before_the_postfix(check, (node, primary), place, Some(entries), read)? {
                    // The call was the entries of a constructor.
                    (built, true) => built,
                    (typed, false) => {
                        let typed = named(check, node, subject.began(), typed)?;
                        let result = result.filter(|_| postfixes.peek().is_none());
                        call(check, node, typed, subject, (entries, result))?
                    }
                }
            }
            // `.(` after an operand names the constructor with no name of
            // the type on its left, whatever stands there: a step with no
            // name is no field (`language/syntax.md`, Grammar, `.`). Its
            // entries are the call after it.
            Postfix::Constructor => {
                let read = |check: &mut Walking<'s>, place| {
                    crate::places::place::read_or_named(check, node, place)
                };
                let (typed, _) = before_the_postfix(check, (node, primary), place, None, read)?;
                let typed = named(check, node, subject.began(), typed)?;
                let entries = postfixes
                    .next_if(|next| next.call().is_some())
                    .and_then(Postfix::call);
                if entries.is_some() {
                    subjects.pop();
                }
                let type_ = former_applied(check, primary, typed)?;
                construct(check, node, type_, Which::Name(None), entries)?
            }
            // `break` is the one field of the name of a loop, which a
            // jump reads (`jumps.rs`, `jump`); no other value has it.
            Postfix::Break => {
                return Err(check.checker.error_found_by(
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
                    &mut check.checker,
                    node,
                    "this after an operand",
                    "syntax.md#grammar",
                ));
            }
        };
        root = Root::Value(typed);
    }
    let read =
        |check: &mut Walking<'s>, place| crate::places::place::read_or_named(check, node, place);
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
    read: impl Fn(&mut Walking<'s>, Place) -> Stopping<crate::places::place::Read>,
) -> Stopping<(Typed, bool)> {
    loop {
        let named = match read(check, place)? {
            crate::places::place::Read::Typed(typed) => return Ok((typed, false)),
            crate::places::place::Read::Named(named) => named,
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
pub(super) fn stands_for_a_type(check: &mut Asking<'_, '_>, typed: &Typed) -> Stopping<bool> {
    if luminus_checker_unification::shapes::kind(
        check,
        luminus_checker_unification::shapes::Stands::AsItStands,
        typed.type_(),
    )? == luminus_checker_unification::shapes::Kind::Sort
    {
        return Ok(true);
    }
    let value = check.typing().value(typed)?;
    Ok(
        match luminus_checker_unification::shapes::called(
            check,
            luminus_checker_unification::shapes::Stands::AsItStands,
            value,
        )? {
            Some((mentioned, _)) => match mentioned.block {
                Some(block) => block.declaration(mentioned.member),
                None => check.checker.rules.writer().declaration(mentioned.member),
            }
            .and_then(luminus_rules::terms::Declaration::former)
            .is_some(),
            _ => false,
        },
    )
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
    let written = check.checker.here.statement().text(name);
    loop {
        if let Some(on) = check.checker.rules.converting().waits_on(value.type_())? {
            let type_ = None;
            let step = Step::Project {
                value,
                subject,
                name,
            };
            return postpone(check, step, type_, on, at_name(name));
        }
        let whole_value = check.typing().value(&value)?;
        let position =
            constructor_field_signs(&mut check.checker, value.type_(), Some(whole_value))?
                .and_then(|(_, signs)| {
                    signs
                        .iter()
                        .position(|field| field.name.as_deref() == Some(written))
                });
        let Some(position) = position else {
            // A path goes through some value of a type to the value.
            if let Some(count) =
                luminus_checker_tokens::moves::mend::pieces::fields(check.checker(), value.type_())?
            {
                let whole =
                    with_its_type(&mut check.tokens().checker.rules, value, subject.began())?;
                value = check
                    .typing()
                    .projection(Fresh::NEW, whole, &subject, count as u32 - 1)?;
                subject = check.checker.rules.counting().subject();
                continue;
            }
            return Err(check.checker.error_found_by(
                Code::NoSuchField,
                "memory.md",
                at_name(name),
                Message::new("this value has no field `{name}`").with("name", text(written)),
            ));
        };
        let whole = with_its_type(&mut check.tokens().checker.rules, value, subject.began())?;
        let whole_type = whole.type_();
        let projected = check
            .typing()
            .projection(Fresh::NEW, whole, &subject, position as u32)?;
        taken_out(&mut check.asking(), whole_type, projected.type_(), name)?;
        return Ok(projected);
    }
}

/// Refuses a field path that takes a value used once out of a value
/// whose constructor its module does not export (LUS4022): the module
/// alone opens its resources. A field that is copied is read through
/// any constructor. A field whose class is not known, as one of a type
/// parameter, is refused with those used once: the same program is
/// written with the parameter `free Type`, which the error says.
// tidy(as_it_stands): the words of a message: whether the type of a field is a type parameter, as
// it stands
fn taken_out(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    type_: Value,
    field_type: Value,
    name: Name,
) -> Stopping<()> {
    let Some((mentioned, _)) = luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(());
    };
    let hidden = check
        .checker
        .members
        .constructors(mentioned.block, mentioned.member)
        .is_some_and(|constructors| constructors.iter().any(|constructor| !constructor.public));
    let Some(module) = check
        .checker
        .members
        .home(mentioned.block)
        .filter(|_| hidden)
    else {
        return Ok(());
    };
    match check
        .checker
        .rules
        .converting()
        .class_of(field_type)
        .refused_as_none()?
    {
        Some(class) if class.used_once != luminus_rules::Answer::No => {}
        _ => return Ok(()),
    }
    // A field whose type is a type parameter is copied where the
    // parameter is declared so.
    // The words of a message: the field's type as it stands.
    let message = match check
        .checker
        .rules
        .converting()
        .weak_head(field_type)?
        .as_it_stands()
        .local()
    {
        Some(_) => Message::new(
            "this field may be used once, as its type is a type parameter, and `{module}` \
             does not export the constructor that holds it: declare the parameter `free \
             Type`, or call a function of the module",
        ),
        None => Message::new(
            "this field is used once, and `{module}` does not export the constructor that \
             holds it: call a function of the module",
        ),
    };
    Err(check.checker.error_found_by(
        Code::TokensOpenedOutsideModule,
        "syntax.md#modules-and-visibility",
        at_name(name),
        message.with("module", text(module.name())),
    ))
}
