//! **A definition of the block.** Its body is walked once with no fuel,
//! as a structural definition is, and kept so where its lists go down.
//! Where they do not (`luminus_checker_state`, `termination.rs`, `close_part`), the part is walked
//! again from its source, in a statement made for it (`again_part`): each
//! definition `f` gets a definition with a fuel, its function walked under
//! the fuel, a name of the part standing for its definition with a fuel
//! there (`luminus_checker_state`, `roles.rs`, `own`); then each `f` is its function calling
//! its definition with a fuel at the fuel of its measure. The first body
//! was never read, since a definition unfolds only once its cycle is
//! whole (`Check::stand_at`), and the new one replaces it
//! (`TermBuilder::rewrite_body`). The scopes of a statement end with it,
//! so the walk of the source is the one that has the hypotheses of each
//! call. What the second walk says but the measure's verdict the first
//! said: where the first walk was refused, the second's other errors
//! rest on that refusal and are withdrawn, as rustc's errors that rest
//! on an `ErrorGuaranteed`; where it was not, any other error of the
//! second walk is a fault of the compiler. A part whose
//! declared types name its definitions, or whose instance binder grows
//! (LUS6004), is not walked again.
//!
//! Time: a definition of the block whose lists do not go down is walked
//! twice.

use crate::termination::fuel::fueled_type;
use crate::termination::measure::{Recursion, binder_entered};
use crate::termination::order::decide;
use crate::walk::root::Walking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::termination::Source;
use luminus_checker_tokens::call::fuel::{Callee, Fuel, Measured, measure_of};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::{At, Place};
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::terms::Member;
use luminus_rules::{Typed, Value};

/// The source of a definition whose value, under its mark, is a
/// function written with its binders and its body; none for any other
/// value, which is not walked again.
pub(crate) fn source_of(
    statement: luminus_abstract_syntax::Statement<'_>,
    index: u32,
    value: luminus_abstract_syntax::Node,
) -> Option<Source> {
    own_function(statement, value)?;
    Some(Source {
        statement: index,
        value,
        walked: false,
    })
}

/// Walks again each part owed it (`walks_again`).
pub(crate) fn again_owed<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_abstract_syntax::Statement<'s>],
) {
    while let Some(part) = check.checker.cycles.take_again() {
        again_part(check, statements, &part);
    }
}

/// What a second walk said since `diagnostics`: the measure's verdict
/// stands, and the first walk said the rest of what the source says.
/// Where it was refused (`refused`), an error of the second walk rests
/// on that refusal and is withdrawn; where it was not, an error is a
/// fault of the compiler. O(what the second walk said).
fn verdicts_only(check: &mut Checker<'_>, diagnostics: usize, refused: bool) {
    let said = check.said.take_said_since(diagnostics);
    for diagnostic in said {
        let measure = matches!(
            diagnostic.code,
            Code::CannotProveItEnds | Code::BudgetPassed
        );
        let error = diagnostic.code.severity() == luminus_diagnostics::Severity::Error;
        if measure || !error {
            check.said.say(diagnostic);
        } else if !refused {
            let place = diagnostic.place;
            check.said.say(diagnostic);
            check.said.say(luminus_diagnostics::Diagnostic::new(
                Code::CompilerFault,
                place,
                Message::new(
                    "a definition walked again with a fuel is refused where its first walk was not",
                ),
            ));
        }
    }
}

/// Whether the first walk of a part said an error in the statement of
/// one of its definitions. O(what the block said).
fn first_walk_refused(check: &Checker<'_>, sources: &[Source]) -> bool {
    check.said.said().iter().any(|diagnostic| {
        diagnostic.code.severity() == luminus_diagnostics::Severity::Error
            && sources
                .iter()
                .any(|source| source.statement == diagnostic.place.statement())
    })
}

/// A definition of a cycle walked again, as the second walk sees it.
struct Again<'s> {
    member: Member,
    /// The definition with a fuel it is rewritten to.
    fueled: Member,
    source: Source,
    function: luminus_abstract_syntax::Node,
    names: Vec<Option<&'s str>>,
    /// The type of the definition with a fuel, and the position of its
    /// fuel.
    typed: Typed,
    position: usize,
}

/// A part whose calls go down by no list, a definition alone or a
/// cycle, walked again from its source
/// (`language/values.md`, How it ends): each definition `f` gets a
/// definition with a fuel, its type with a last binder `fuel:
/// Accessible(T, less, m)`, whose body is `f`'s function walked again,
/// in one statement for the cycle, where a name of the cycle stands for
/// its definition with a fuel (`luminus_checker_state`, `roles.rs`, `own`). Each call leaves
/// the fuel out and is kept where it stands (`at_call`), and once every
/// body is walked the cycle's measure is found, one order for all of it,
/// each definition's measure a value over its binders (`decide`). The
/// definitions with a fuel close as a cycle of their own, which goes
/// down by the fuel, a piece at each call. Then each `f` is its function
/// calling its definition with a fuel at the fuel of its measure, in a
/// statement of its own. The first bodies were never read: they unfold
/// only once the cycle is whole. Time: one walk of each function, the
/// measure's decisions, and a call for each definition.
fn again_part<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_abstract_syntax::Statement<'s>],
    members: &[Member],
) {
    let mut sources = Vec::with_capacity(members.len());
    for member in members {
        let Some(source) = check.checker.cycles.walk_source_again(*member) else {
            return;
        };
        sources.push(source);
    }
    let refused = first_walk_refused(&check.checker, &sources);
    let first = sources[0].statement;
    check.start_statement(statements[first as usize], first);
    let limits = check.checker.members.admissions().limits();
    check.checker.rules.within(limits);
    let diagnostics = check.checker.said.said().len();
    let declared = check.checker.members.places().len();
    // The reasons of the first walk stand for the first bodies alone.
    check.checker.members.forget_reasons_of(members);
    let walked = walk_part(check, statements, members, &sources);
    let (outcome, part) = match walked {
        Ok((part, maker)) => (Ok(()), Some((part, maker))),
        Err(stop) => (Err(stop), None),
    };
    check.checker.cycles.clear_renamed();
    crate::statement_end::members_owed::statement_ends(check, outcome, diagnostics, declared);
    verdicts_only(&mut check.checker, diagnostics, refused);
    let Some((part, maker)) = part else {
        for &member in members {
            match check.checker.rules.failed(member) {
                // A definition walked again keeps the type its name was
                // bound to when its statement first ended.
                luminus_rules::FailedMember::KeepsItsType
                | luminus_rules::FailedMember::HasNoType => {}
            }
        }
        return;
    };
    for again in &part {
        rewritten(check, statements, again, (maker, refused));
    }
}

/// The walk of a cycle again, in the statement of its first definition:
/// each definition with a fuel declared and walked, then the measure.
// tidy(forces_wait definition_ends): the measure of a definition that calls itself, decided where
// its cycle is walked
fn walk_part<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_abstract_syntax::Statement<'s>],
    members: &[Member],
    sources: &[Source],
) -> Stopping<(Vec<Again<'s>>, Value)> {
    let first_unknown = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    let mut part = Vec::with_capacity(members.len());
    let mut measured = Vec::with_capacity(members.len());
    for (&member, &source) in members.iter().zip(sources) {
        let statement = in_statement(
            &mut check.checker.here,
            &mut check.statement_walk,
            statements,
            source.statement,
        );
        let function =
            own_function(statement, source.value).ok_or(luminus_rules::Wrong::malformed())?;
        let names = binder_names(check, statement, function);
        let type_ = declared_type(check.checker(), member)?;
        let (typed, made, position) = fueled_type(check, function, type_, &names)?;
        let fueled = crate::definitions::statement::reserve(&mut check.checker, At::Node(function));
        check.checker.rules.declare(fueled, &typed)?;
        let value = check.typing().value(&typed)?;
        crate::definitions::statement::decide_by_type(&mut check.checker.rules, fueled, value);
        check.checker.cycles.renamed(member, fueled);
        measured.push(Measured::of(Callee::Member(fueled), position, made));
        part.push(Again {
            member,
            fueled,
            source,
            function,
            names,
            typed,
            position,
        });
    }
    let fuel = Fuel {
        members: measured,
        current: 0,
    };
    let (fuel, walked) = luminus_checker_tokens::view::framed(check, fuel, |check| {
        for (at, again) in part.iter().enumerate() {
            check
                .tokens
                .change_last_frame::<Fuel, ()>(|fuel| {
                    let before = std::mem::replace(&mut fuel.current, at);
                    ((), Box::new(move |fuel| fuel.current = before))
                })
                .ok_or(luminus_rules::Wrong::malformed())?;
            let function = walk_fueled(check, statements, again)?;
            let defined = check
                .checker
                .rules
                .typing()
                .body_at_declared(again.fueled, function)?;
            check.statement_owed.body(defined);
        }
        Ok::<_, luminus_checker_state::checker::Stop>(())
    })?;
    walked?;
    // Said at the definition of the part written first in the source, in
    // its own statement.
    let first = part
        .iter()
        .min_by_key(|again| again.source.statement)
        .ok_or(luminus_rules::Wrong::malformed())?;
    let place = Place::new(first.source.statement, At::Node(first.function));
    let what = if part.len() == 1 {
        Recursion::Function
    } else {
        Recursion::Cycle
    };
    let at = luminus_checker_tokens::waits::stages::Boundary::definition_ends();
    let maker = decide(check, (&fuel, at), place, what)?;
    crate::statement_end::ends::finish(check, first_unknown)?;
    Ok((part, maker))
}

/// Stands the walk in a statement of the block: its syntax, the places
/// it says, and none of what was read off the syntax of the one before,
/// whose nodes are numbered in that statement.
fn in_statement<'s>(
    here: &mut luminus_checker_state::here::StatementInWork<'s>,
    statement_walk: &mut crate::walk::statement::StatementWalk<'s>,
    statements: &[luminus_abstract_syntax::Statement<'s>],
    index: u32,
) -> luminus_abstract_syntax::Statement<'s> {
    let statement = statements[index as usize];
    if here.statement_index() != index {
        statement_walk.stand_in_another();
    }
    here.stand_in_statement(statement, index);
    statement
}

/// The declared type of a definition, as a value.
fn declared_type(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    member: Member,
) -> Stopping<Value> {
    use luminus_rules::terms::Read;
    let type_ = match check.rules.writer().declaration(member) {
        Some(
            luminus_rules::terms::Declaration::Definition { type_, .. }
            | luminus_rules::terms::Declaration::Declared { type_ },
        ) => type_,
        _ => return Err(luminus_rules::Wrong::malformed().into()),
    };
    Ok(check
        .rules
        .evaluate(type_, luminus_rules::Environment::EMPTY)?)
}

/// The names of the binders of a function, by their places in its
/// type: each binder it writes by its name, and each `_` in the place of
/// an argument in the type of one, a binder of its own before it, by
/// none, as the walk of its signature reads them
/// (`luminus_checker_asking`, `function_drivers.rs`, `of_signature`).
fn binder_names<'s>(
    check: &Walking<'s>,
    statement: luminus_abstract_syntax::Statement<'s>,
    function: luminus_abstract_syntax::Node,
) -> Vec<Option<&'s str>> {
    match statement.expression(function).function() {
        Some(luminus_abstract_syntax::FunctionWritten::Function { binders, .. }) => {
            let binders: Vec<luminus_abstract_syntax::Node> = binders.collect();
            luminus_checker_asking::function_drivers::of_signature(&check.checker, &binders)
                .into_iter()
                .map(|item| match item {
                    luminus_checker_asking::function_drivers::Item::Binder(binder) => statement
                        .binder(binder)
                        .bound()
                        .map(|(name, _)| statement.text(name)),
                    luminus_checker_asking::function_drivers::Item::Hole(_)
                    | luminus_checker_asking::function_drivers::Item::Closed(..)
                    | luminus_checker_asking::function_drivers::Item::Stated(..) => None,
                })
                .collect()
        }
        Some(luminus_abstract_syntax::FunctionWritten::Lambda { parameters, .. }) => parameters
            .map(|parameter| {
                statement
                    .pattern(parameter)
                    .bare()
                    .map(|name| statement.text(name))
            })
            .collect(),
        Some(luminus_abstract_syntax::FunctionWritten::Type { .. }) | None => Vec::new(),
    }
}

/// The body of a definition with a fuel: the function of its
/// definition, walked under its binders and the fuel, as the member in
/// work.
fn walk_fueled<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_abstract_syntax::Statement<'s>],
    again: &Again<'s>,
) -> Stopping<Typed> {
    let statement = in_statement(
        &mut check.checker.here,
        &mut check.statement_walk,
        statements,
        again.source.statement,
    );
    let body = function_body(statement, again.function).ok_or(luminus_rules::Wrong::malformed())?;
    let label = statement
        .expression(again.function)
        .function()
        .and_then(luminus_abstract_syntax::FunctionWritten::label);
    let label = label.map(|label| (statement.text(label), again.member));
    let names = &again.names;
    let count = again.position + 1;
    let walk = |check: &mut Walking<'s>| {
        luminus_rules::Typing::member_inside(check, again.fueled, |check, awaited, _| {
            let expected = check
                .typing()
                .as_expected(&again.typed)
                .map_err(luminus_checker_state::checker::Stop::from)?;
            luminus_rules::Typing::definition_walk(check, |check| {
                luminus_checker_asking::function_drivers::function_driven(
                    check,
                    (expected, Some(awaited)),
                    None,
                    count,
                    |check, position| {
                        names
                            .get(position)
                            .copied()
                            .flatten()
                            .map(|name| check.checker.rules.name(name))
                    },
                    |check, position, local, mark| match names.get(position) {
                        Some(name) => check.checker.scope.enter(*name, local),
                        None => {
                            binder_entered(&mut check.tokens, local);
                            check.checker.scope.enter_own(local, mark);
                        }
                    },
                    |check, _, asked| {
                        crate::loops::local_recursion::function_body(check, |check| {
                            luminus_checker_tokens::in_front::body(check, (asked, None), |check| {
                                crate::loops::local_recursion::body(check, body, asked)
                            })
                        })
                    },
                )
            })
        })
    };
    let names = (
        luminus_checker_state::checker::SelfValue(Some(again.member)),
        crate::walk::statement::SelfLabel(label),
    );
    luminus_structures::setting::with(check, names, walk)
}

/// A definition of a cycle walked again, rewritten in a statement of its
/// own: its function calling its definition with a fuel, with its
/// binders and the fuel of its measure, which `maker` makes. Its
/// errors are those of the second walk (`refused`, `verdicts_only`).
fn rewritten<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_abstract_syntax::Statement<'s>],
    again: &Again<'s>,
    (maker, refused): (Value, bool),
) {
    let index = again.source.statement;
    check.start_statement(statements[index as usize], index);
    let limits = check.checker.members.admissions().limits();
    check.checker.rules.within(limits);
    let diagnostics = check.checker.said.said().len();
    let declared = check.checker.members.places().len();
    check.statement_walk.define(again.member);
    let first_unknown = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    let names = &again.names;
    let count = again.position;
    let node = again.function;
    let fueled = again.fueled;
    let body = luminus_rules::Typing::definition_body(check, again.member, |check, awaited, _| {
        crate::definitions::definition::body_driven(check, again.member, |check, expected| {
            let depth = check.checker.scope.entries().len();
            luminus_checker_asking::function_drivers::function_driven(
                check,
                (expected, Some(awaited)),
                None,
                count,
                |check, position| {
                    names
                        .get(position)
                        .copied()
                        .flatten()
                        .map(|name| check.checker.rules.name(name))
                },
                |check, position, local, mark| {
                    let name = names.get(position).copied().flatten();
                    check.checker.scope.enter_marked(name, local, mark);
                },
                |check, _, asked| {
                    crate::loops::local_recursion::function_body(check, |check| {
                        luminus_checker_tokens::in_front::body(check, (asked, None), |check| {
                            let locals: Vec<luminus_rules::Local> = check.checker.scope.entries()
                                [depth..]
                                .iter()
                                .map(|entry| entry.local)
                                .collect();
                            let callee = check.typing().mention(
                                luminus_rules::Fresh::NEW,
                                luminus_rules::terms::Target::Own(fueled),
                            )?;
                            let subject = check.checker.rules.counting().subject();
                            let called = luminus_checker_tokens::call::checked::called(
                                check,
                                callee,
                                &subject,
                                count + 1,
                                |check, parameter| {
                                    if parameter.position < count {
                                        let local = locals[parameter.position];
                                        let typed = check
                                            .typing()
                                            .variable(luminus_rules::Fresh::NEW, local)?;
                                        return luminus_checker_tokens::call::checked::checked(
                                            &mut check.tokens(),
                                            node,
                                            typed,
                                            parameter.expected,
                                        );
                                    }
                                    let measure = measure_of(
                                        &mut check.asking(),
                                        parameter.expected.type_(),
                                    )?;
                                    let value = luminus_checker_asking::unify::applied(
                                        &mut check.asking(),
                                        luminus_rules::Callee::Value(maker),
                                        &[measure],
                                    )?
                                    .0;
                                    let typed =
                                        check.checker.rules.writing().written_typed(value)?;
                                    luminus_checker_tokens::call::checked::checked(
                                        &mut check.tokens(),
                                        node,
                                        typed,
                                        parameter.expected,
                                    )
                                },
                            )?;
                            luminus_checker_tokens::call::checked::checked(
                                &mut check.tokens(),
                                node,
                                called,
                                asked,
                            )
                        })
                    })
                },
            )
        })
        .and_then(|body| crate::statement_end::ends::finish(check, first_unknown).map(|()| body))
    });
    // The rules write the new body where the statement ends.
    let outcome = body.map(|body| check.statement_owed.body(body));
    let walked =
        crate::statement_end::members_owed::statement_ends(check, outcome, diagnostics, declared);
    verdicts_only(&mut check.checker, diagnostics, refused);
    if !walked {
        match check.checker.rules.failed(again.member) {
            // A definition walked again keeps the type its name was bound
            // to when its statement first ended.
            luminus_rules::FailedMember::KeepsItsType | luminus_rules::FailedMember::HasNoType => {}
        }
    }
}

/// The function a value is, under its mark, where it is one written
/// with its body: a function with its binders, or a lambda whose
/// parameters are names.
fn own_function(
    statement: luminus_abstract_syntax::Statement<'_>,
    value: luminus_abstract_syntax::Node,
) -> Option<luminus_abstract_syntax::Node> {
    let form = match luminus_names::marks::marking(statement, value) {
        luminus_names::marks::Marking::Kind(_, operand) => operand,
        luminus_names::marks::Marking::Plain
        | luminus_names::marks::Marking::Sort(..)
        | luminus_names::marks::Marking::Type(..)
        | luminus_names::marks::Marking::Constant(_)
        | luminus_names::marks::Marking::Holding { .. } => value,
    };
    let walked = match statement.expression(form).function() {
        Some(luminus_abstract_syntax::FunctionWritten::Function { .. }) => true,
        Some(luminus_abstract_syntax::FunctionWritten::Lambda { mut parameters, .. }) => {
            parameters.all(|parameter| statement.pattern(parameter).bare().is_some())
        }
        Some(luminus_abstract_syntax::FunctionWritten::Type { .. }) | None => false,
    };
    walked.then_some(form)
}

/// The body of the function a definition is (`own_function`).
fn function_body(
    statement: luminus_abstract_syntax::Statement<'_>,
    function: luminus_abstract_syntax::Node,
) -> Option<luminus_abstract_syntax::Node> {
    statement
        .expression(function)
        .function()
        .and_then(luminus_abstract_syntax::FunctionWritten::body)
}
