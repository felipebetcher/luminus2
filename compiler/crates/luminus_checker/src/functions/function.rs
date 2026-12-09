//! A function and a lambda (`language/syntax.md`, Functions, Lambdas).
//!
//! A function's signature is walked into its type first (`signatures.rs`),
//! then its body under its binders as a front (`luminus_checker_tokens`, `in_front.rs`, `body`). The
//! signature is read once, where the function is written (`Signature`):
//! a function a block binds by name is read so before its statement, and
//! that reading is the type of the function in the body or, where the
//! rules say it chooses at compile time, written back over the locals
//! it closes over as the type of a member of its own (`local.rs`). A
//! function written in a body that calls itself is a join point
//! (`local_recursion.rs`, `local_recursion`). A function with no `->` takes the kind
//! of the function type expected, and `function () { body }` where nothing
//! is expected is a function with no binder and no value (`Form`).
//!
//! A lambda takes its type, and the kind of its function, from the type
//! expected; each pattern of a parameter is a binding in front of its
//! body. A lambda whose binder is of a type not known yet, an unknown at
//! its head, waits for what its statement fixes (the search, a later
//! entry), and is walked where its statement ends with what is left open
//! (`steps.rs`, a step that chooses). A binder left open there of a
//! `tracked` sort is the lambda's environment (`environment.rs`): this is
//! the shape a callee that takes a lambda with its tokens declares, as
//! `make` of `trade.lus`, `create` of `invariant.lus` and `spawn`.
//!
//! A tracked function's body counts its tokens wherever the function
//! stands (`luminus_rules`, `Check::function_begins`), and no lambda is
//! offered a token of the scope around it but through its environment
//! (`Check::made_outside_lambda`, `luminus_checker_tokens`, `request.rs`).
//!
//! Time: O(the binders) beside the walks of the signature and the body.

use crate::blocks::block::unit_typed;
use crate::calls::entries::{Callee, Entries, One, read_entries};
use crate::functions::signatures::binders_to;
use crate::statement_end::ends::Unsettled;
use crate::walk::entries::written_type;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, FunctionWritten, Node, Pattern};
use luminus_checker_asking::function_drivers::{Item, argument_holes, driven, of_signature};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::{blame, text};
use luminus_checker_state::checker::{
    Reading as _, Refused, Stop, Stopping, Tried, node as at_node,
};
use luminus_checker_state::waited::{AnswerOrWait, Waited};
use luminus_checker_tokens::call::checked::stand_at;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_names::marks::{Marking, marking};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::KindStated;
use luminus_rules::terms::{Kind, Unknown};
use luminus_rules::{
    Asked, AwaitedBody, AwaitedSignature, Expected, Fresh, Nesting, Refusal, Typed, Value,
};

/// What is told the type of a function before its body is read.
type Declare<'a, 's> = &'a mut dyn FnMut(&mut Walking<'s>, &Typed) -> Stopping<()>;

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
    DeclareOnceEnded(Declare<'a, 's>),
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
/// reads one, and only `SettledSignature::over_locals` makes one of
/// another, so the two cannot read a signature twice; it is not `Clone`,
/// so one reading serves one function.
pub(crate) struct Signature {
    typed: Typed,
    type_: Value,
    /// Its binders as its rule sees them, those it closes over first.
    binders: Vec<Item>,
    /// The statement that ends before its body reads it: the one it is
    /// read in, or, for a function in a body, what was read of it since
    /// it settled (`SettledSignature::in_body`).
    unsettled: Unsettled,
}

impl Signature {
    /// Fills what the signature leaves open, as at the end of a statement,
    /// and begins another for what is read of it next
    /// (`SettledSignature`).
    pub(crate) fn settled(self, check: &mut Walking<'_>) -> Stopping<SettledSignature> {
        let Self {
            typed,
            type_,
            binders,
            unsettled,
        } = self;
        unsettled.end(check)?;
        Ok(SettledSignature {
            typed,
            type_,
            binders,
            read_since: Unsettled::begin(&mut check.asking()),
        })
    }
}

/// A signature of a function a block binds by name whose statement ended
/// where it was read (`Signature::settled`), and what is read of it
/// since, as a statement begun as it ended: whether the function is
/// chosen at compile time (`local.rs`, `read`) and the binding whose
/// value it is. That statement ends before a body in the block reads the
/// signature (`in_body`, `function_read`), or gives way to the reading of
/// it as the type of a member of its own (`over_locals`).
pub(crate) struct SettledSignature {
    typed: Typed,
    type_: Value,
    binders: Vec<Item>,
    /// What is read of the signature since it settled.
    read_since: Unsettled,
}

impl SettledSignature {
    /// The type, as a value.
    pub(crate) fn type_(&self) -> Value {
        self.type_
    }

    /// The signature of a function in the body, whose body reads it once
    /// what was read of it since it settled is settled too.
    pub(crate) fn in_body(self) -> Signature {
        let Self {
            typed,
            type_,
            binders,
            read_since,
        } = self;
        Signature {
            typed,
            type_,
            binders,
            unsettled: read_since,
        }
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
        check: &mut Walking<'_>,
        closed: Vec<Item>,
        awaited: AwaitedSignature,
    ) -> Stopping<Signature> {
        let unsettled = Unsettled::begin(&mut check.asking());
        let Self {
            typed: read,
            type_: read_type,
            binders: read_binders,
            read_since,
        } = self;
        // The signature read where the function is written is given up,
        // and this statement reads it again: what was read of it since it
        // settled, whether it is chosen at compile time, is of the
        // statement of the block that binds it, which ends it.
        read_since.left_open();
        check.typing().given_up(read);
        let mut binders = Vec::with_capacity(closed.len());
        for item in &closed {
            let Item::Closed(index, _) = *item else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            let local = check.local_members.closed(index);
            let (mark, constant) = local.binder();
            binders.push(luminus_rules::ClosedBinder {
                local: local.local,
                mark,
                constant,
            });
        }
        let typed = check
            .checker
            .rules
            .writing()
            .written_over_locals(read_type, &binders, awaited)?;
        let type_ = check.typing().value(&typed)?;
        let mut items = closed;
        items.extend(read_binders);
        Ok(Signature {
            typed,
            type_,
            binders: items,
            unsettled,
        })
    }
}

/// A `function` with its binders and its result written: a function type
/// where it has no body, and otherwise a function, whose type is the one
/// its binders and its result write, read before the body (`Before`).
/// `awaited` says what it is of the member in work, where it is its value.
pub(crate) fn function<'s>(
    check: &mut Walking<'s>,
    node: Node,
    kind: Option<KindStated>,
    before: Before<'_, 's>,
    awaited: Awaited,
) -> Stopping<Written> {
    // With no body it is the function type its signature writes.
    if let Some(Form { body: None, .. }) = form(check.checker.here.statement(), node) {
        let (typed, binders) = signature_walked(check, node, kind, awaited.signature)?;
        let type_ = check.typing().value(&typed)?;
        warn_defaults(check, &binders, type_)?;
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
    label: Option<luminus_abstract_syntax::Name>,
    binders: Vec<Node>,
    result: Option<Node>,
    body: Option<Node>,
}

fn form(statement: luminus_abstract_syntax::Statement<'_>, node: Node) -> Option<Form> {
    match statement.expression(node).function()? {
        FunctionWritten::Function {
            label,
            binders,
            result,
            body,
        } => Some(Form {
            label,
            binders: binders.collect(),
            result,
            body: Some(body),
        }),
        FunctionWritten::Type { binders, result } => Some(Form {
            label: None,
            binders: binders.collect(),
            result,
            body: None,
        }),
        FunctionWritten::Lambda { parameters, body } if parameters.is_empty() => Some(Form {
            label: None,
            binders: Vec::new(),
            result: None,
            body: Some(body),
        }),
        FunctionWritten::Lambda { .. } => None,
    }
}

/// The type the binders and the result of a function write, read where
/// the function is written, as a part whose place the rule of the function
/// decides: the one reading of a signature (`Signature`).
pub(crate) fn signature(
    check: &mut Walking<'_>,
    node: Node,
    kind: Option<KindStated>,
    awaited: Option<AwaitedSignature>,
) -> Stopping<Signature> {
    let unsettled = Unsettled::begin(&mut check.asking());
    let mut binders = Vec::new();
    let typed = luminus_rules::Typing::part_apart(check, |check| {
        let (typed, read) = signature_walked(check, node, kind, awaited)?;
        binders = read;
        Ok::<_, Stop>(typed)
    })?;
    let type_ = check.typing().value(&typed)?;
    warn_defaults(check, &binders, type_)?;
    Ok(Signature {
        typed,
        type_,
        binders,
        unsettled,
    })
}

/// The walk of `signature`, with the binders as its rule sees them.
fn signature_walked(
    check: &mut Walking<'_>,
    node: Node,
    kind: Option<KindStated>,
    awaited: Option<AwaitedSignature>,
) -> Stopping<(Typed, Vec<Item>)> {
    let statement = check.checker.here.statement();
    let Some(Form {
        binders, result, ..
    }) = form(statement, node)
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    // A result written `constant U` makes a function the checker runs,
    // of result `U` (`language/values.md`, Functions the checker runs).
    let (result, checked) = match result {
        Some(result) => match marking(statement, result) {
            Marking::Constant(operand) => (Some(operand), true),
            Marking::Plain
            | Marking::Sort(..)
            | Marking::Kind(..)
            | Marking::Type(..)
            | Marking::Holding { .. } => (Some(result), false),
        },
        None => (None, false),
    };
    if checked && kind.is_some_and(|kind| kind.kind() != Kind::Checked) {
        return Err(check.checker.error_found_by(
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
        true => Some(KindStated::Written(Kind::Checked)),
        false => kind.or(result.is_none().then_some(KindStated::Written(Kind::Runs))),
    };
    let mut binders = of_signature(&check.checker, &binders);
    // The body of `main` of one of its types is entered under what the
    // first thread holds (`root_module.rs`).
    if crate::definitions::root_module::is_main_function(check, node) {
        let written = binders.clone();
        let entered = crate::definitions::root_module::entered(check, node, |check| {
            // A `main` of none of the three types is entered under
            // nothing: its signature as written is read apart and given
            // up, and the rules say whether it is one of them.
            let fits = luminus_checker_state::checker::attempt(check, |check| {
                let typed = written_signature(check, stated, None, &written, (node, result))?;
                let type_ = check.typing().value(&typed)?;
                check.typing().given_up(typed);
                let fits = check.typing().main_fits(type_).refused_as_none()?.is_some();
                Ok(Tried::<(), bool>::GivenUp(fits))
            })?;
            Ok(matches!(fits, Tried::GivenUp(true)))
        })?;
        binders.extend(entered.into_iter().map(|type_| Item::Stated(node, type_)));
    }
    let signature = written_signature(check, stated, awaited, &binders, (node, result))?;
    Ok((signature, binders))
}

/// The function type a signature writes, its binders as its rule sees
/// them and its result.
fn written_signature(
    check: &mut Walking<'_>,
    stated: Option<KindStated>,
    awaited: Option<AwaitedSignature>,
    binders: &[Item],
    (node, result): (Node, Option<Node>),
) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    let (signature, _) = binders_to(
        check,
        stated,
        (None, awaited),
        binders,
        |check| match result {
            Some(result) => {
                // A result that is no tuple has no field to add. In the
                // text of a role's expected type, `_` is no field: it
                // stands where the compiler reads nothing, a hole the
                // comparison with the declared type fills
                // (`luminus_names`, `role_table.rs`).
                let mut holes = Vec::new();
                if statement.expression(result).tuple_type().is_none() && !check.role_read.is_read()
                {
                    argument_holes(statement, result, &mut holes);
                }
                if let Some(&hole) = holes.first() {
                    return Err(check.checker.error_found_by(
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
            None => unit_typed(&mut check.checker, node),
        },
    )?;
    Ok(signature)
}

/// A `function` with a body whose signature was read (`signature`), as
/// `function`.
pub(crate) fn function_read<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (before, awaited): (Before<'_, 's>, Option<AwaitedBody>),
    signature: Signature,
) -> Stopping<Written> {
    let statement = check.checker.here.statement();
    let Some(Form {
        label,
        body: Some(body),
        ..
    }) = form(statement, node)
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Signature {
        typed: signature,
        type_,
        binders,
        unsettled,
    } = signature;
    let depth = check.checker.scope.entries().len();
    let declare_none = !matches!(before, Before::Declare(_) | Before::DeclareOnceEnded(_));
    // The body reads the signature only once its statement is settled.
    let signature = match before {
        // The member is told its type where its definition finishes, which
        // ends every statement of it (`definition.rs`).
        Before::Declare(declare) => {
            // `declare` finishes the definition first, which ends every
            // statement of it, this one among them.
            unsettled.left_open();
            declare(check, &signature)?;
            signature
        }
        Before::DeclareOnceEnded(declare) => {
            unsettled.end(check)?;
            declare(check, &signature)?;
            signature
        }
        Before::Expected(expected) => {
            compared_ahead(check, type_, expected)?;
            unsettled.end(check)?;
            signature
        }
        Before::Nothing => {
            unsettled.end(check)?;
            signature
        }
    };
    // `self` inside a function written in a body is no name of the
    // definition around it, and names it again once the function ends.
    let names_nothing = declare_none && check.statement_walk.self_function() != Some(node);
    // A function written in a body that calls itself, by `self` or by
    // its label, is a function whose body is a join point called with
    // its binders (`local_recursion.rs`, `local_recursion`).
    let recursive = names_nothing
        && crate::loops::local_recursion::calls_itself(&check.checker.here, label, Some(body));
    let names: Vec<Option<&'s str>> = binders
        .iter()
        .map(|item| match item {
            Item::Binder(binder) => statement
                .binder(*binder)
                .bound()
                .map(|(name, _)| statement.text(name)),
            Item::Hole(_) | Item::Stated(..) => None,
            Item::Closed(index, _) => Some(check.local_members.closed(*index).name),
        })
        .collect();
    // The function is of the kind of the type its signature writes.
    let walk = |check: &mut Walking<'s>| {
        let function = check
            .typing()
            .function_of(Fresh::NEW, &signature, binders.len(), awaited)
            .map_err(Stop::from);
        function.and_then(|step| {
            driven(
                check,
                step,
                |_, _| None,
                |check, position, local, mark| {
                    // A binder that stands for a local closed over is named
                    // by its level inside the member (`local.rs`).
                    if let Item::Closed(index, _) = binders[position] {
                        let level = luminus_checker_state::checker::next_level(
                            check.checker.scope.entries(),
                        );
                        check.local_members.closed_at(index as usize, level);
                    }
                    check
                        .checker
                        .scope
                        .enter_marked(names[position], local, mark);
                    stand_at(check.tokens().checker, at_node(binders[position].node()));
                },
                |check, _, result| {
                    // Its binders are the entries of the scope from `depth` on.
                    let locals: Vec<luminus_rules::Local> = check.checker.scope.entries()[depth..]
                        .iter()
                        .map(|entry| entry.local)
                        .collect();
                    crate::loops::local_recursion::function_body(check, |check| {
                        luminus_checker_tokens::in_front::body(check, (result, None), |check| {
                            match recursive {
                                true => crate::loops::local_recursion::local_recursion(
                                    check,
                                    node,
                                    label.map(|label| statement.text(label)),
                                    (type_, &names, &locals),
                                    body,
                                    result,
                                ),
                                false => crate::loops::local_recursion::body(check, body, result),
                            }
                        })
                    })
                },
            )
        })
    };
    let function = match names_nothing {
        true => luminus_structures::setting::with(
            check,
            luminus_checker_state::checker::SelfValue(None),
            walk,
        ),
        false => walk(check),
    };
    check.checker.scope.leave(depth);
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
// tidy(drops_error): a comparison ahead of the rule of the function, taken back where it does not
// fit: the rule compares the two again once the body is read, and refuses or waits there
fn compared_ahead(check: &mut Walking<'_>, written: Value, expected: Value) -> Stopping<()> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        Ok(
            match luminus_checker_asking::unify::fits_or_waits(
                &mut check.asking(),
                written,
                expected,
            ) {
                Ok(()) => Tried::Kept(()),
                Err(_) => Tried::GivenUp(()),
            },
        )
    })?;
    match tried {
        Tried::Kept(()) => Ok(crate::walk::steps::drain(check)?),
        Tried::GivenUp(()) => Ok(()),
    }
}

/// A lambda: the rule of a function against the type expected, which
/// gives the types of its binders. Its list is by position: it lists the
/// binders its type writes, and binds an implicit one by name; a binder it
/// does not list is in scope with no name
/// (`language/syntax.md`, Lambdas).
pub(crate) fn lambda<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (parameters, body): (Children<'s>, Node),
    expected: Expected,
    awaited: Option<AwaitedBody>,
) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other refusal of the telescope, a wait among them, passes up whole"
    )]
    let telescope = check
        .checker
        .rules
        .converting()
        .telescope(expected.type_())
        .map_err(|refusal| match refusal {
            Refusal::Wrong(luminus_rules::Wrong::NotAFunction) => {
                luminus_rules::Wrong::FunctionUnexpected.into()
            }
            other => Stop::from(other),
        })?;
    let mut signs = check.checker.rules.converting().signature(&telescope)?;
    signs.drain(..telescope.given() as usize);
    // The binder its body reads the tokens of the scope around through,
    // where the type expected leaves one open (`environment.rs`).
    let environment = crate::functions::environment::binder(check, &telescope)?;
    let patterns = read_entries(
        &mut check.checker,
        node,
        parameters,
        &signs,
        Callee::Erased,
        Entries::Patterns,
        One::ByPlace,
    )?;
    // A parameter is a name or `_`: a pattern among them is a parameter
    // of a name nobody wrote, bound at the head of the body
    // (`luminus_abstract_syntax`).
    let mut names = Vec::with_capacity(signs.len());
    for (pattern, sign) in patterns.iter().zip(&signs) {
        names.push(match pattern.map(|pattern| statement.pattern(pattern)) {
            Some(Pattern::Binder {
                name: Some(name),
                alias: None,
            }) => Some(statement.text(name)),
            None if sign.asked != Asked::Written => None,
            None => {
                return Err(check.checker.error(
                    Code::WrongNumberOfArguments,
                    at_node(node),
                    Message::new("the lambda does not list the binder `{name}` of its type")
                        .with("name", text(sign.name.as_deref().unwrap_or(""))),
                ));
            }
            Some(_) => None,
        });
    }
    let depth = check.checker.scope.entries().len();
    // A lambda states no kind: it takes that of the type expected.
    luminus_checker_asking::function_drivers::function_driven(
        check,
        (expected, awaited),
        None,
        names.len(),
        // The name of a binder is what a term prints: a name nobody
        // wrote prints as none.
        |check, position| {
            names[position]
                .filter(|name| !luminus_abstract_syntax::unwritten(name))
                .map(|name| check.checker.rules.name(name))
        },
        |check, position, local, mark| {
            check
                .checker
                .scope
                .enter_marked(names[position], local, mark);
            stand_at(
                check.tokens().checker,
                at_node(patterns[position].unwrap_or(node)),
            );
        },
        |check, _, result| {
            let walk = |check: &mut Walking<'s>| {
                crate::loops::local_recursion::function_body(check, |check| {
                    luminus_checker_tokens::in_front::body(check, (result, None), |check| {
                        crate::loops::local_recursion::body(check, body, result)
                    })
                })
            };
            // Each binder is the entry of the scope its position makes.
            let Some((position, kept)) = environment else {
                return walk(check);
            };
            let binder = check.checker.scope.entries()[depth + position].local;
            crate::functions::environment::within(check, (node, binder, kept), walk)
        },
    )
}

/// The first binder of the function type expected whose type is an
/// unknown of a `tracked` sort not solved, where the type expected is a
/// function type: what a token of its statement fixes, or else its
/// environment (`environment.rs`). A lambda waits on it until the end of
/// its statement; a binder of any other type not known yet is left to the
/// lambda's body and the entries after it.
pub(crate) fn open_binder(
    check: &mut Walking<'_>,
    expected: Expected,
) -> Stopping<Option<Unknown>> {
    // As it stands: a type expected that is no function type has no such
    // binder.
    if check
        .checker
        .rules
        .converting()
        .weak_head(expected.type_())?
        .as_it_stands_or_fault()?
        .function_type()
        .is_none()
    {
        return Ok(None);
    }
    let telescope = check
        .checker
        .rules
        .converting()
        .telescope(expected.type_())?;
    Ok(crate::functions::environment::binder(check, &telescope)?.map(|(_, unknown)| unknown))
}

/// Warns of each binder of a function type that writes `= _` and that
/// no call can find (LUS2053), with the fix that takes `= _` off: of a
/// function, and of a constructor, whose fields are its binders. Where
/// whether a stage answers a binder waits, it is read where the
/// statement ends (`members_owed.rs`, `defaults_owed`).
pub(crate) fn warn_defaults(
    check: &mut Walking<'_>,
    binders: &[Item],
    type_: Value,
) -> Stopping<()> {
    match defaults_found_by_no_stage(&mut check.asking(), type_)? {
        AnswerOrWait::Answer(positions) => say_defaults(&mut check.asking(), binders, positions),
        AnswerOrWait::Waits(_) => {
            check.statement_owed.defaults(binders.to_vec(), type_);
            Ok(())
        }
    }
}

/// The warning of `warn_defaults`, read where the statement ends, after
/// its stages: what still waits there is an unknown its end said it could
/// not infer, and nothing more is said of it.
pub(crate) fn defaults_owed(
    check: &mut Walking<'_>,
    binders: &[Item],
    type_: Value,
) -> Stopping<()> {
    match defaults_found_by_no_stage(&mut check.asking(), type_)? {
        AnswerOrWait::Answer(positions) => say_defaults(&mut check.asking(), binders, positions),
        AnswerOrWait::Waits(_) => Ok(()),
    }
}

/// The places among the binders of `type_` of each that writes `= _` and
/// that no stage can answer (`language/syntax.md`, What is left out), or
/// the unknown that decides it.
fn defaults_found_by_no_stage(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    type_: Value,
) -> Stopping<AnswerOrWait<Vec<usize>>> {
    let found_by_no_rule = match Waited::keeping(
        check
            .checker
            .rules
            .converting()
            .defaults_no_call_finds(type_)
            .decided(),
    ) {
        Ok(AnswerOrWait::Answer(Ok(found))) => found,
        Ok(AnswerOrWait::Answer(Err(Refused { .. }))) => {
            return Ok(AnswerOrWait::Answer(Vec::new()));
        }
        Ok(AnswerOrWait::Waits(on)) => return Ok(AnswerOrWait::Waits(on)),
        Err(ended) => return Err(ended.into()),
    };
    // A binder of a trait the table of instances fills is found there,
    // and one whose type a decider answers is decided (`luminus_checker_search`, `driver.rs`).
    let mut positions = Vec::new();
    for (position, type_) in found_by_no_rule {
        let answered = luminus_checker_asking::instances::of_the_table(
            &mut check.asking().checker.rules,
            type_,
        )
        .and_then(|table| {
            Ok(table || luminus_checker_asking::unify::answers(&mut check.asking(), type_, true)?)
        });
        match Waited::keeping(answered) {
            Ok(AnswerOrWait::Answer(true)) => {}
            Ok(AnswerOrWait::Answer(false)) => positions.push(position),
            Ok(AnswerOrWait::Waits(on)) => return Ok(AnswerOrWait::Waits(on)),
            Err(ended) => return Err(ended.into()),
        }
    }
    Ok(AnswerOrWait::Answer(positions))
}

/// LUS2053 at each binder of `positions`.
fn say_defaults(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    binders: &[Item],
    positions: Vec<usize>,
) -> Stopping<()> {
    let statement = check.checker.here.statement();
    for position in positions {
        let Some(Item::Binder(binder)) = binders.get(position) else {
            continue;
        };
        let form = statement.binder(*binder);
        let (Some((name, _)), Some(default)) = (form.bound(), form.default()) else {
            continue;
        };
        let place = check.checker.here.place(at_node(default));
        // The `=` before the default.
        let equals = check.checker.here.place(luminus_names::At::Before(default));
        let diagnostic = luminus_diagnostics::Diagnostic::new(
            Code::DefaultNoCallCanFind,
            place,
            Message::new(
                "nothing a call writes fixes `{name}`, and nothing answers for its type: a call that leaves it out cannot find it",
            )
            .with("name", text(statement.text(name))),
        )
        .with_edit(equals, "")
        .with_edit(place, "");
        check.checker.said.say(diagnostic);
    }
    Ok(())
}

/// A `function` a block binds by name, whose signature was read where
/// the statement began (`local.rs`), walked as `infer` walks it.
pub(crate) fn infer_function<'s>(
    check: &mut Walking<'s>,
    node: Node,
    signature: crate::functions::function::Signature,
) -> Stopping<Typed> {
    stand_at(check.tokens().checker, at_node(node));
    luminus_rules::Typing::part(check, |check| {
        check.nested(|check| {
            crate::functions::function::function_read(
                check,
                node,
                (Before::Nothing, None),
                signature,
            )
            .map(|written| written.typed)
        })
    })
    .map_err(|stop| blame(&mut check.checker, stop, at_node(node)))
}

/// Where a function written with a kind mark stands where a function type
/// of another kind is expected, the comparison of the two is the mark's
/// (`language/theory.md`, Where marks are written): the setting that
/// names it at the function (`CheckAsked`), none elsewhere. O(1)
/// beside the kind of the type expected.
pub(crate) fn kind_asked(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
    kind: Option<Kind>,
    expected: Expected,
) -> Stopping<luminus_checker_state::checker::CheckAsked> {
    let section = match (kind, expected_kind(&mut check.rules, expected)?) {
        (Some(stated), Some(asked)) if stated != asked => Some("theory.md#where-marks-are-written"),
        (Some(_) | None, _) => None,
    };
    let place = check.here.place(at_node(node));
    Ok(luminus_checker_state::checker::CheckAsked(
        section.map(|section| (place, section)),
    ))
}

/// The kind of the function type expected, where one is and its kind is
/// found: what a function that writes no kind takes.
// tidy(as_it_stands): the type a function is walked against, where it is a function type: an
// unknown expected is none, and the function's own type solves it, as the rule of a function does
// not wait (`luminus_rules`, a function type holds its kind)
pub(crate) fn expected_kind(
    rules: &mut luminus_rules::Check<'_>,
    expected: Expected,
) -> Stopping<Option<Kind>> {
    // As it stands: a type expected that is no function type has no such
    // binder.
    if rules
        .converting()
        .weak_head(expected.type_())?
        .as_it_stands()
        .function_type()
        .is_none()
    {
        return Ok(None);
    }
    Ok(rules.converting().telescope(expected.type_())?.kind())
}
