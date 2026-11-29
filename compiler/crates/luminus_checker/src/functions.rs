//! A function and a lambda (`language/syntax.md`, Functions, Lambdas).
//!
//! A function's signature is walked into its type first (`signatures.rs`),
//! then its body under its binders as a front (`front.rs`, `body`). The
//! signature is read once, where the function is written (`Signature`):
//! a function a block binds by name is read so before its statement, and
//! that reading is the type of the function in the body or, where the
//! rules say it chooses at compile time, written back over the locals
//! it closes over as the type of a member of its own (`local.rs`). A
//! function written in a body that calls itself is a join point
//! (`loops.rs`, `local_recursion`). A function with no `->` takes the kind
//! of the function type expected, and `function () { body }` where nothing
//! is expected is a function with no binder and no value (`Form`).
//!
//! A lambda takes its type, and the kind of its function, from the type
//! expected; each pattern of a parameter is a binding in front of its
//! body. A lambda whose binder is of a type not known yet, an unknown at
//! its head, waits for what its statement fixes (the search, a later
//! entry), and is walked where its statement ends with what is left open
//! (`walk.rs`, a step that chooses). A binder left open there of a
//! `tracked` sort is the lambda's environment (`environment.rs`): this is
//! the shape a callee that takes a lambda with its tokens declares, as
//! `make` of `trade.lus`, `create` of `invariant.lus` and `spawn`.
//!
//! A tracked function's body counts its tokens wherever the function
//! stands (`luminus_rules`, `Check::function_begins`), and no lambda is
//! offered a token of the scope around it but through its environment
//! (`Check::made_outside_lambda`, `tokens/request.rs`).
//!
//! Time: O(the binders) beside the walks of the signature and the body.

use luminus_diagnostics::{Code, Message};

use luminus_rules::terms::{Kind, Unknown};
use luminus_rules::{
    Asked, AwaitedBody, AwaitedSignature, Environment, Expected, Fresh, FunctionStep, Refusal,
    Typed, Value,
};
use luminus_syntax::{BinderForm, Children, Expression, Node, Pattern};

use crate::call::{Callee, Entries, One, read_entries};
use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::ends::settle_statement;
use crate::expression::{stand_at, text, written_type};
use crate::front::{self};
use crate::marks::{Marking, marking};
use crate::signatures::{Item, argument_holes, binders_to, of_signature};
use crate::statements::{unit_typed, writing};
use crate::unify::Since;

/// What is told the type of a function before its body is read.
pub(crate) type Declare<'a, 's> = &'a mut dyn FnMut(&mut Elaborator<'s>, &Typed) -> Elab<()>;

/// What a function written with its signature meets before its body is
/// read. The signature is the declared type of the function: compared
/// with the type expected of it, and then what it leaves open is filled
/// as at the end of a statement, before the body reads it. A join point
/// of the body takes its types, and a call of it asks their class.
pub(crate) enum Before<'a, 's> {
    /// Nothing is known of its type but what it writes.
    Nothing,
    /// The type expected of the function.
    Expected(Value),
    /// The member it is the whole value of, told its type, which ends
    /// the walk of the signature itself (`definition.rs`).
    Declare(Declare<'a, 's>),
    /// The member it is the whole value of, told its type once what the
    /// signature leaves open is filled as at the end of a statement: a
    /// member a block binds (`local.rs`).
    Settled(Declare<'a, 's>),
}

/// What a function the source writes is of the member in work, each
/// given by the step that begins it (`luminus_rules`, `AwaitedBody` and
/// `AwaitedSignature`): the body, whose binders are the parameters of the
/// member, and the signature, its declared type, whose binders stand at
/// the same positions. Each is moved into the one rule it is for.
#[derive(Default)]
pub(crate) struct Awaited {
    pub(crate) body: Option<AwaitedBody>,
    pub(crate) signature: Option<AwaitedSignature>,
}

/// What a `function` of the source gives.
pub(crate) struct Written {
    /// The function, or the function type where it has no body.
    pub(crate) typed: Typed,
    pub(crate) type_: Value,
    /// The type its signature writes, where it has a body.
    pub(crate) signature: Option<Typed>,
}

/// The type the binders and the result of a function write, read once,
/// where the function is written: what its rule takes, as the function
/// it is there or as a member of its own (`local.rs`). Only `signature`
/// reads one, and only `over_locals` makes one of another, so the two
/// cannot read a signature twice; it is not `Clone`, so one reading
/// serves one function.
pub(crate) struct Signature {
    typed: Typed,
    type_: Value,
    /// Its binders as its rule sees them, those it closes over first.
    binders: Vec<Item>,
    /// Where its statement began, for what it leaves open.
    since: Since,
}

impl Signature {
    /// The type, as a value.
    pub(crate) fn type_(&self) -> Value {
        self.type_
    }

    /// Fills what the signature leaves open, as at the end of a statement.
    pub(crate) fn settle(&mut self, check: &mut Elaborator<'_>) -> Elab<()> {
        settle_statement(check, self.since)?;
        self.since = Since::begin(check);
        Ok(())
    }

    /// The signature as that of a member of its own over the locals of the
    /// scope it closes over (`local.rs`): a binder before its own for each,
    /// and each of those locals read as its binder, written back from the
    /// value read where the function is written (`Check::written_over_locals`),
    /// which stands nowhere and is given up. It is read as the declared
    /// type `awaited` of that member in work. The writer stands where the
    /// member is written. O(the type written).
    pub(crate) fn over_locals(
        self,
        check: &mut Elaborator<'_>,
        closed: Vec<Item>,
        awaited: AwaitedSignature,
    ) -> Elab<Self> {
        let since = Since::begin(check);
        check.given_up(self.typed);
        let mut binders = Vec::with_capacity(closed.len());
        for item in &closed {
            let Item::Closed(index, _) = *item else {
                return Err(luminus_rules::Wrong::Malformed.into());
            };
            let local = check.elaboration.closed[index as usize];
            let (mark, constant) = local.binder();
            binders.push(luminus_rules::ClosedBinder {
                local: local.local,
                mark,
                constant,
            });
        }
        let typed = check.written_over_locals(self.type_, &binders, awaited)?;
        let type_ = check.value(&typed)?;
        let mut items = closed;
        items.extend(self.binders);
        Ok(Self {
            typed,
            type_,
            binders: items,
            since,
        })
    }
}

/// A `function` with its binders and its result written: a function type
/// where it has no body, and otherwise a function, whose type is the one
/// its binders and its result write, read before the body (`Before`).
/// `awaited` says what it is of the member in work, where it is its value.
pub(crate) fn function<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    kind: Option<Kind>,
    before: Before<'_, 's>,
    awaited: Awaited,
) -> Elab<Written> {
    // With no body it is the function type its signature writes.
    if let Some(Form { body: None, .. }) = form(check.elaboration.statement, node) {
        let (typed, binders) = signature_walked(check, node, kind, awaited.signature)?;
        let type_ = check.value(&typed)?;
        warn_defaults(check, &binders, type_);
        let type_ = typed.type_();
        return Ok(Written {
            typed,
            type_,
            signature: None,
        });
    }
    let signature = signature(check, node, kind, awaited.signature)?;
    function_read(check, node, (before, awaited.body), signature)
}

/// A `function` as its rule reads it. A lambda of no parameter where
/// nothing is expected is a function with no binder and no `->`
/// (`language/syntax.md`, Functions), and reads so too.
struct Form {
    label: Option<luminus_syntax::Token>,
    binders: Vec<Node>,
    result: Option<Node>,
    body: Option<Node>,
}

fn form(statement: luminus_syntax::Statement<'_>, node: Node) -> Option<Form> {
    match statement.expression(node) {
        Expression::Function {
            name,
            binders,
            result,
            body,
        } => Some(Form {
            label: name,
            binders: binders.collect(),
            result,
            body,
        }),
        Expression::Lambda { parameters, body } if parameters.is_empty() => Some(Form {
            label: None,
            binders: Vec::new(),
            result: None,
            body: Some(body),
        }),
        _ => None,
    }
}

/// The type the binders and the result of a function write, read where
/// the function is written, as a part whose place the rule of the function
/// decides: the one reading of a signature (`Signature`).
pub(crate) fn signature(
    check: &mut Elaborator<'_>,
    node: Node,
    kind: Option<Kind>,
    awaited: Option<AwaitedSignature>,
) -> Elab<Signature> {
    let since = Since::begin(check);
    let mut binders = Vec::new();
    let typed = luminus_rules::Typing::part_apart(check, |check| {
        let (typed, read) = signature_walked(check, node, kind, awaited)?;
        binders = read;
        Ok::<_, Stop>(typed)
    })?;
    let type_ = check.value(&typed)?;
    warn_defaults(check, &binders, type_);
    Ok(Signature {
        typed,
        type_,
        binders,
        since,
    })
}

/// The walk of `signature`, with the binders as its rule sees them.
fn signature_walked(
    check: &mut Elaborator<'_>,
    node: Node,
    kind: Option<Kind>,
    awaited: Option<AwaitedSignature>,
) -> Elab<(Typed, Vec<Item>)> {
    let statement = check.elaboration.statement;
    let Some(Form {
        binders, result, ..
    }) = form(statement, node)
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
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
        return Err(check.elaboration.error_found_by(
            Code::MarkDoesNotFit,
            "values.md#constants-and-keys",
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
    let binders = of_signature(check, &binders);
    let (signature, _) = binders_to(
        check,
        stated,
        (None, awaited),
        &binders,
        |check| match result {
            Some(result) => {
                // A result that is no tuple has no field to add.
                let mut holes = Vec::new();
                if !matches!(statement.expression(result), Expression::TupleType { .. }) {
                    argument_holes(statement, result, &mut holes);
                }
                if let Some(&hole) = holes.first() {
                    return Err(check.elaboration.error_found_by(
                        Code::CannotInfer,
                        "syntax.md#application",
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
        },
    )?;
    Ok((signature, binders))
}

/// A `function` with a body whose signature was read (`signature`), as
/// `function`.
pub(crate) fn function_read<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (before, awaited): (Before<'_, 's>, Option<AwaitedBody>),
    signature: Signature,
) -> Elab<Written> {
    let statement = check.elaboration.statement;
    let Some(Form {
        label,
        body: Some(body),
        ..
    }) = form(statement, node)
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let Signature {
        typed: signature,
        type_,
        binders,
        since,
    } = signature;
    let depth = check.elaboration.scope.len();
    // `self` inside a function written in a body is no name of the
    // definition around it, and names it again once the function ends.
    let outer_self = check.elaboration.of_statement.self_value;
    let declare_none = !matches!(before, Before::Declare(_) | Before::Settled(_));
    match before {
        Before::Declare(declare) => declare(check, &signature)?,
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
    if declare_none && check.elaboration.of_statement.self_function != Some(node) {
        check.elaboration.of_statement.self_value = None;
    }
    // A function written in a body that calls itself, by `self` or by
    // its label, is a function whose body is a join point called with
    // its binders (`loops.rs`, `local_recursion`).
    let recursive = declare_none
        && check.elaboration.of_statement.self_function != Some(node)
        && crate::loops::calls_itself(check, label, Some(body));
    let names: Vec<Option<&'s str>> = binders
        .iter()
        .map(|item| match item {
            Item::Binder(binder) => match statement.binder(*binder) {
                BinderForm::Binder { name, .. } => Some(statement.token_text(name)),
                _ => None,
            },
            Item::Hole(_) => None,
            Item::Closed(index, _) => Some(check.elaboration.closed[*index as usize].name),
        })
        .collect();
    // The function is of the kind of the type its signature writes.
    let function = check
        .function_of(Fresh::NEW, &signature, binders.len(), awaited)
        .map_err(Stop::from);
    let function = function.and_then(|step| {
        driven(
            check,
            step,
            |_, _| None,
            |check, position, local, mark| {
                // A binder that stands for a local closed over is named
                // by its level inside the member (`local.rs`).
                let run = &mut check.elaboration;
                if let Item::Closed(index, _) = binders[position] {
                    run.closed[index as usize].level =
                        Some(crate::elaboration::next_level(&run.scope));
                }
                run.enter_marked(names[position], local, mark);
                stand_at(check, at_node(binders[position].node()));
            },
            |check, _, result| {
                // Its binders are the entries of the scope from `depth` on.
                let locals: Vec<Value> = check.elaboration.scope[depth..]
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
        )
    });
    check.elaboration.leave(depth);
    if declare_none {
        check.elaboration.of_statement.self_value = outer_self;
    }
    Ok(Written {
        typed: function?,
        type_,
        signature: Some(signature),
    })
}

/// The rule of a function, driven (`luminus_rules`, `binders.rs`): each
/// binder states none and takes the type's, named as `name` says at its
/// position; `entered` is told each binder entered before the next part
/// is walked, and `body` walks the body under every binder at the result
/// type.
pub(crate) fn driven<'s>(
    check: &mut Elaborator<'s>,
    mut step: FunctionStep,
    mut name: impl FnMut(&mut Elaborator<'s>, usize) -> Option<luminus_rules::terms::Name>,
    mut entered: impl FnMut(&mut Elaborator<'s>, usize, Value, Option<luminus_rules::terms::Class>),
    body: impl FnOnce(&mut Elaborator<'s>, Environment, Expected) -> Elab<Typed>,
) -> Elab<Typed> {
    let mut body = Some(body);
    loop {
        step = match step {
            FunctionStep::Binder(asking) => {
                for &(position, local, mark) in asking.entered() {
                    entered(check, position, local, mark);
                }
                let named = name(check, asking.position());
                asking.answer_stated(check, named)?
            }
            FunctionStep::Body(asking) => {
                for &(position, local, mark) in asking.entered() {
                    entered(check, position, local, mark);
                }
                let body = body.take().ok_or(luminus_rules::Wrong::Malformed)?;
                let walked = body(check, asking.inside(), asking.expected())?;
                asking.answer(check, walked)?
            }
            FunctionStep::Waits(waiting) => crate::unify::went_on(check, *waiting)?,
            FunctionStep::Typed(typed) => return Ok(typed),
        }
    }
}

/// The rule of a function against the type expected, of the kind
/// `stated` where it states one and of `count` binders, driven
/// (`driven`); `awaited` is given where it is the body a member or a join
/// point in work awaits (`luminus_rules`, `AwaitedBody`). The binders
/// `entered` enters are left when the rule ends, on every path: the scope
/// is a bracket the caller cannot leave open.
pub(crate) fn function_driven<'s>(
    check: &mut Elaborator<'s>,
    (expected, awaited): (Expected, Option<AwaitedBody>),
    stated: Option<Kind>,
    count: usize,
    name: impl FnMut(&mut Elaborator<'s>, usize) -> Option<luminus_rules::terms::Name>,
    entered: impl FnMut(&mut Elaborator<'s>, usize, Value, Option<luminus_rules::terms::Class>),
    body: impl FnOnce(&mut Elaborator<'s>, Environment, Expected) -> Elab<Typed>,
) -> Elab<Typed> {
    let depth = check.elaboration.scope.len();
    let typed = check
        .function(Fresh::NEW, expected, (stated, count), awaited)
        .map_err(Stop::from)
        .and_then(|step| driven(check, step, name, entered, body));
    check.elaboration.leave(depth);
    typed
}

/// Compares the type a function's signature writes with the type
/// expected of the function, before its body is read, so that what the
/// expected type fixes is filled by it and not by a later stage. Where
/// the two differ nothing is kept: the rule of the function, once its
/// body is read, says so.
fn compared_ahead(check: &mut Elaborator<'_>, written: Value, expected: Value) -> Elab<()> {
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
        Tried::Kept(()) => crate::stages::drain(check),
        Tried::GivenUp(()) => Ok(()),
    }
}

/// A lambda: the rule of a function against the type expected, which
/// gives the types of its binders. Its list is by position: it lists the
/// binders its type writes, and binds an implicit one by name; a binder it
/// does not list is in scope with no name
/// (`language/syntax.md`, Lambdas).
pub(crate) fn lambda<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (parameters, body): (Children<'s>, Node),
    expected: Expected,
    awaited: Option<AwaitedBody>,
) -> Elab<Typed> {
    let statement = check.elaboration.statement;
    let telescope = check
        .telescope(expected.type_())
        .map_err(|refusal| match refusal {
            Refusal::Wrong(luminus_rules::Wrong::NotAFunction) => {
                luminus_rules::Wrong::FunctionUnexpected.into()
            }
            other => Stop::Refusal(other),
        })?;
    let mut signs = check.signature(&telescope)?;
    signs.drain(..telescope.given() as usize);
    // The binder its body reads the tokens of the scope around through,
    // where the type expected leaves one open (`environment.rs`).
    let environment = crate::environment::binder(check, &telescope)?;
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
                return Err(check.elaboration.error(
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
    let depth = check.elaboration.scope.len();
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
    crate::functions::function_driven(
        check,
        (expected, awaited),
        None,
        names.len(),
        |check, position| names[position].map(|name| check.check.name(name)),
        |check, position, local, mark| {
            check.elaboration.enter_marked(names[position], local, mark);
            stand_at(check, at_node(patterns[position].unwrap_or(node)));
        },
        |check, _, result| {
            // Each binder is the entry of the scope its position makes.
            let opened: Vec<OpenedBinder> = (0..names.len())
                .filter_map(|position| {
                    opened(position)
                        .map(|pattern| (pattern, check.elaboration.scope[depth + position].local))
                })
                .collect();
            if let Some((position, kept)) = environment {
                let Value::Local(binder) = check.elaboration.scope[depth + position].local else {
                    return Err(luminus_rules::Wrong::Malformed.into());
                };
                crate::environment::begins(check, node, binder, kept);
            }
            let walked = crate::loops::function_body(check, |check| {
                front::body(check, (result, None), |check| {
                    // Each pattern is a binding of its binder, in order, in
                    // front of the body.
                    for (pattern, local) in opened {
                        let Value::Local(binder) = local else {
                            return Err(luminus_rules::Wrong::Malformed.into());
                        };
                        let typed = luminus_rules::Typing::part_apart(check, |check| {
                            check.variable(Fresh::NEW, binder)
                        })?;
                        let mut writing = writing(check)?;
                        writing.new_statement();
                        let bound = crate::rows::bind_rows(
                            check,
                            &mut writing,
                            "syntax.md#functions",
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
            });
            let ended = match environment {
                Some(_) => crate::environment::ends(check),
                None => Ok(()),
            };
            let walked = walked?;
            ended?;
            Ok(walked)
        },
    )
}

/// The first binder of the function type expected whose type is an
/// unknown of a `tracked` sort not solved, where the type expected is a
/// function type: what a token of its statement fixes, or else its
/// environment (`environment.rs`). A lambda waits on it until the end of
/// its statement; a binder of any other type not known yet is left to the
/// lambda's body and the entries after it.
pub(crate) fn open_binder(check: &mut Elaborator<'_>, expected: Expected) -> Elab<Option<Unknown>> {
    if !matches!(check.weak_head(expected.type_())?, Value::FunctionType(_)) {
        return Ok(None);
    }
    let telescope = check.telescope(expected.type_())?;
    Ok(crate::environment::binder(check, &telescope)?.map(|(_, unknown)| unknown))
}

/// Warns of each binder of a function type that writes `= _` and that
/// no call can find (LUS2053), with the fix that takes `= _` off: of a
/// function, and of a constructor, whose fields are its binders.
pub(crate) fn warn_defaults(check: &mut Elaborator<'_>, binders: &[Item], type_: Value) {
    let Ok(found_by_no_rule) = check.defaults_no_call_finds(type_) else {
        return;
    };
    // A binder of a trait the table of instances fills is found there,
    // and one whose type a decider answers is decided (`deciders.rs`).
    let mut positions = Vec::new();
    for (position, type_) in found_by_no_rule {
        if !crate::operators::of_the_table(check, type_)
            && !matches!(crate::deciders::answers(check, type_, true), Ok(true))
        {
            positions.push(position);
        }
    }
    let statement = check.elaboration.statement;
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
        let run = &mut check.elaboration;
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
type OpenedBinder = (Node, Value);
