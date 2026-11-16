//! A function and a lambda (`language/syntax.md`, Functions, Lambdas).
//!
//! A function's signature is walked into its type first (`signatures.rs`),
//! then its body under its binders as a front (`front.rs`, `body`). A
//! function written in a body that calls itself is a join point
//! (`loops.rs`, `local_recursion`). A lambda takes its type, and the kind
//! of its function, from the type expected; each pattern of a parameter is
//! a binding in front of its body.
//!
//! Time: O(the binders) beside the walks of the signature and the body.

use luminus_diagnostics::{Code, Message};

use luminus_kernel::{Asked, Binds, Expected, Fresh, Refusal, Typed, Value};
use luminus_syntax::{BinderForm, Children, Expression, Node, Pattern};
use luminus_terms::{Kind, Member, Unknown};

use crate::call::{Callee, Entries, One, read_entries};
use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{stand_at, text, written_type};
use crate::front::{self};
use crate::marks::{Marking, marking};
use crate::scoped::{Scoped, during};
use crate::signatures::{Item, argument_holes, binders_to, of_signature};
use crate::statements::{unit_typed, writing};
use crate::unify::{Since, settle_statement};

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
    /// the walk of the signature itself (`definition.rs`); with the
    /// member and the label that `self` and the label name in its body.
    Declare(Declare<'a, 's>, (Member, Option<(&'s str, Member)>)),
    /// The member it is the whole value of, told its type once what the
    /// signature leaves open is filled as at the end of a statement: a
    /// member a block binds (`local.rs`).
    Settled(Declare<'a, 's>),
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
pub(crate) fn function_over<'s>(
    check: &mut Ck<'s>,
    node: Node,
    closed: Vec<Item>,
    declare: Declare<'_, 's>,
) -> Elab<Written> {
    function_with(check, node, None, Before::Settled(declare), closed)
}

/// The type the binders and the result of a function write, with its
/// binders as its rule sees them, those it closes over first.
fn signature(
    check: &mut Ck<'_>,
    node: Node,
    kind: Option<Kind>,
    closed: Vec<Item>,
) -> Elab<(Typed<Unknown>, Vec<Item>)> {
    let statement = check.run().statement;
    let Expression::Function {
        binders, result, ..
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
    let (signature, _) = binders_to(check, stated, None, &binders, |check| match result {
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
    Ok((signature, binders))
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
        name: label, body, ..
    } = statement.expression(node)
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let since = Since::begin(check);
    let (signature, binders) = signature(check, node, kind, closed)?;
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
    // A function that is the whole value of a definition names it.
    let scoped = &check.run().scoped;
    let (mut self_value, mut self_label) = (scoped.self_value(), scoped.self_label());
    let own = scoped.self_function() == Some(node);
    let declare_none = !matches!(before, Before::Declare(..) | Before::Settled(_));
    match before {
        Before::Declare(declare, (member, label)) => {
            declare(check, &signature)?;
            (self_value, self_label) = (Some(member), label);
        }
        Before::Settled(declare) => {
            settle_statement(check, since)?;
            declare(check, &signature)?;
        }
        Before::Expected(expected) => {
            compared_ahead(check, type_, expected)?;
            settle_statement(check, since)?;
        }
        Before::Nothing => settle_statement(check, since)?,
    }
    if declare_none && !own {
        self_value = None;
    }
    let setting = (
        Scoped::SELF_VALUE.to(self_value),
        Scoped::SELF_LABEL.to(self_label),
    );
    during(check, setting, |check| {
        own_body(
            check,
            (node, label, body),
            (signature, type_, &binders),
            declare_none && !own,
            depth,
        )
    })
}

/// The body of a function whose signature is walked: `recursive` where
/// it is a function written in a body, which may call itself.
fn own_body<'s>(
    check: &mut Ck<'s>,
    (node, label, body): (Node, Option<luminus_syntax::Token>, Node),
    (signature, type_, binders): (Typed<Unknown>, Value<Unknown>, &[Item]),
    in_body: bool,
    depth: usize,
) -> Elab<Written> {
    let statement = check.run().statement;
    // A function written in a body that calls itself, by `self` or by
    // its label, is a function whose body is a join point called with
    // its binders (`loops.rs`, `local_recursion`).
    let recursive = in_body && crate::loops::calls_itself(check, label, Some(body));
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
            crate::loops::function_body(check, |check| {
                front::body(check, (result, None), |check| match recursive {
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
            })
        },
    );
    check.run_mut().leave(depth);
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
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
        Ok(
            match crate::unify::fits_or_waits(check, written, expected) {
                Ok(()) => Tried::Kept(()),
                Err(_) => Tried::GivenUp(()),
            },
        )
    })?;
    match tried {
        Tried::Kept(()) => crate::unify::drain(check),
        Tried::GivenUp(()) => Ok(()),
    }
}

/// A lambda: the rule of a function against the type expected, which
/// gives the types of its binders. Its list is by position: it lists the
/// binders its type writes, and binds an implicit one by name; a binder it
/// does not list is in scope with no name
/// (`language/syntax.md`, Lambdas).
pub(crate) fn lambda<'s>(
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
        One::ByPlace,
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
            crate::loops::function_body(check, |check| {
                front::body(check, (result, None), |check| {
                    // Each pattern is a binding of its binder, in order, in
                    // front of the body.
                    for (pattern, local) in opened {
                        let Value::Local(binder) = local else {
                            return Err(luminus_kernel::Wrong::Malformed.into());
                        };
                        let typed = check
                            .walked_apart(|check| check.variable(Fresh::NEW, binder))?
                            .part();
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
                        );
                        front::put(check, writing);
                        bound?;
                    }
                    crate::loops::body(check, body, result)
                })
            })
        },
    );
    check.run_mut().leave(depth);
    function
}

/// Warns of each binder of a function type that writes `= _` and that
/// no call can find (LUS2053), with the fix that takes `= _` off: of a
/// function, and of a constructor, whose fields are its binders.
pub(crate) fn warn_defaults(check: &mut Ck<'_>, binders: &[Item], type_: Value<Unknown>) {
    // A binder of a trait the table of instances fills is found there,
    // and one whose type a decider answers is decided (`deciders.rs`).
    let mut table = |check: &mut Ck<'_>, type_| {
        crate::operators::of_the_table(check, type_)
            || matches!(crate::deciders::answers(check, type_, true), Ok(true))
    };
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
