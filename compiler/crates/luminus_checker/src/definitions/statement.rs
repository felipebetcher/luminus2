//! A statement of a block of a file: what it declares and defines, a
//! module bound by a pattern, a budget and an instance stated on what it
//! declared, and a member reserved when its type is known, so the type of
//! a member mentions only the members before it. A member is decided as
//! soon as it has a type where the type alone says: an action, or an
//! erased function.
//!
//! Time: O(1) for each statement beside the walk of its declaration and
//! its definition.

use crate::definitions::definition::{
    TypeEnds, declaration_converts, declared, define_ahead, definition, signature, top_level_class,
};
use crate::definitions::roles::{RoleOwed, defined_ahead, state_role};
use crate::definitions::types::type_definition;
use crate::walk::entries::{form_walked, not_built};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Declaring, Name, Node, StatementForm};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{
    Reading as _, Stop, Stopping, name as at_name, node as at_node,
};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::members::Own;
use luminus_checker_state::resolve::{no_field, stands_for};
use luminus_checker_state::waited::Ending;
use luminus_checker_state::waited::{AnswerOrWait, Waited};
use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_names::marks::{Marking, marking};
use luminus_names::names::{At, Export, Failure, Found, Gives, NotChecked, Stands};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::{Acts, Declaration, Kind, Known, Member, Read};
use luminus_rules::{Value, Wrong};
use std::sync::Arc;

/// Says what a member is by its type, as soon as it has one: an action
/// where the type takes or gives a value used once, and none where the
/// type is of an erased function, which runs nothing. Any other member is
/// decided when the block ends.
// tidy(drops_error): what a member is is decided by its type as soon as that is known, and where
// that waits or is not read, where the block ends (`actions.rs`, `settle`)
pub(crate) fn decide_by_type(rules: &mut luminus_rules::Check<'_>, member: Member, type_: Value) {
    let decided = match rules.typing().acts_by_type(type_) {
        Ok(true) => Some(true),
        Ok(false) => match rules.converting().telescope(type_) {
            Ok(telescope) if telescope.kind() == Some(Kind::Erased) => Some(false),
            _ => None,
        },
        Err(_) => None,
    };
    if let Some(decided) = decided {
        let acts = match decided {
            // An action by its type alone has a reason of its own.
            true => Acts::Yes {
                rank: std::num::NonZeroU32::MIN,
            },
            false => Acts::No,
        };
        rules.state_acts(member, acts);
    }
}

/// A forward declaration with no definition is an error, and its name is
/// assumed at its type.
pub(super) fn undefined(check: &mut Checker<'_>) {
    let writer = &mut check.rules;
    let mut left: Vec<(Member, u32)> = check
        .members
        .own()
        .values()
        .filter(|own| !own.defined)
        .filter_map(|own| Some((own.member?, own.statement)))
        .collect();
    left.sort_unstable();
    for &(member, _) in &left {
        match writer.failed(member) {
            // The block ends here: every statement that mentions it was
            // walked against the type its declaration bound.
            luminus_rules::FailedMember::KeepsItsType | luminus_rules::FailedMember::HasNoType => {}
        }
        let place = check.members.places()[member.index()];
        check.said.say(Diagnostic::new(
            Code::DeclarationWithoutDefinition,
            place,
            Message::new(""),
        ));
    }
}

/// A new member, at the place its errors are reported.
pub(crate) fn reserve(check: &mut Checker<'_>, at: At) -> Member {
    let writer = &mut check.rules;
    let place = check.here.place(at);
    check.members.reserved_at(place);
    writer.reserve_member()
}

/// Refuses a name that the file or the block already defines.
fn new_name<'s>(check: &mut Checker<'s>, name: Name) -> Stopping<&'s str> {
    let written = check.here.statement().text(name);
    let now = check.here.statement_index();
    let earlier = check.members.own().contains_key(written)
        || check
            .members
            .names()
            .entries()
            .get(written)
            .is_some_and(|named| named.statement < now);
    if earlier {
        return Err(check.error_found_by(
            Code::NameDefinedTwice,
            "syntax.md#definitions",
            at_name(name),
            Message::new("`{name}` is defined before")
                .with("name", Named::Text(written.to_owned())),
        ));
    }
    Ok(written)
}

/// A statement of a definition's block, one form, walked through the
/// form's door (`form_walked`) at the part it walks first: the value of a
/// binding or a definition, the type of a declaration. So it returns no
/// wait, and one that leaves the form is said there.
pub(super) fn statement<'s>(check: &mut Walking<'s>, exports: &mut Vec<Export>) -> Ending<()> {
    let statement = check.checker.here.statement();
    let at = match statement.statement(statement.root()) {
        StatementForm::Binding { value, .. } | StatementForm::Definition { value, .. } => value,
        StatementForm::Declaration { declared_type, .. }
        | StatementForm::External { declared_type, .. } => declared_type,
        StatementForm::Write { .. } | StatementForm::Expression(_) | StatementForm::Error => {
            statement.root()
        }
    };
    form_walked(check, at, |check| form(check, exports))
}

/// The walk of the one form of a statement of a definition's block.
fn form<'s>(check: &mut Walking<'s>, exports: &mut Vec<Export>) -> Stopping<()> {
    let first = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    let (statement, index) = (
        check.checker.here.statement(),
        check.checker.here.statement_index(),
    );
    let export = |name: &str, public: bool, member: Option<Member>| Export {
        name: name.to_owned(),
        statement: index,
        public,
        gives: Gives::Own(member),
    };
    match statement.statement(statement.root()) {
        StatementForm::Binding { pattern, value, .. } => {
            module_pattern(check, exports, pattern, value)
        }
        StatementForm::Definition {
            name,
            public,
            declared_type: None,
            value,
            ..
        } if !check
            .checker
            .members
            .own()
            .contains_key(statement.text(name))
            && let Some(stands) = stands_for(&mut check.checker, value)? =>
        {
            // The name is the module, or the field of a module, that the
            // path ends in.
            let written = new_name(&mut check.checker, name)?;
            exports.push(Export {
                name: written.to_owned(),
                statement: index,
                public,
                gives: Gives::Alias(stands.clone()),
            });
            Ok(())
        }
        StatementForm::Declaration {
            name,
            public,
            declared_type,
        } => {
            let written = new_name(&mut check.checker, name)?;
            let reserved = reserve(&mut check.checker, at_name(name));
            // Its attributes are the definition's, and stand where the
            // definition may have them (`language/syntax.md`, Attributes).
            let target = definition_target(&check.checker.here, written);
            let attributes = luminus_checker_state::attributes::read(
                &mut check.checker,
                statement.attributes(statement.root()),
                target,
                luminus_checker_state::attributes::Ahead::default(),
            );
            // The attributes read, or the stop of reading them, which is
            // said below.
            let (read, unread) = match attributes {
                Ok(read) => (Some(read), None),
                Err(stop) => (None, Some(stop)),
            };
            let ahead = read
                .as_ref()
                .map_or_else(Default::default, |read| read.ahead);
            let instance = read.as_ref().and_then(|read| read.instance);
            let role = read.as_ref().and_then(|read| read.role);
            // The declaration stands with its type where only an
            // attribute failed: the two are two places. The type, or the
            // stop of the declaration, which passes up where the
            // statement ends.
            let declared = signature(check, reserved, declared_type, TypeEnds::Alone(first))
                .and_then(|declared| {
                    check.checker.rules.declare(reserved, &declared.0)?;
                    Ok(declared)
                });
            let (declared, type_) = match declared {
                Ok((typed, type_)) => (Ok(typed), Some(type_)),
                Err(stop) => (Err(stop), None),
            };
            let mut class_refused = false;
            let placed = match (&read, type_) {
                (Some(attributes), Some(type_)) => {
                    match declared_kind(&mut check.checker.rules, type_) {
                        Ok(kind) => luminus_checker_state::attributes::placed(
                            &mut check.checker,
                            attributes,
                            &kind,
                        ),
                        Err(stop) => {
                            class_refused = true;
                            Err(stop)
                        }
                    }
                }
                (None, _) => unread.map_or(Ok(()), Err),
                (Some(_), None) => Ok(()),
            };
            // A log is stated on the former the declaration makes, as
            // on an `external`: the definition is the member declared.
            let declared = match (declared, type_, &read, &placed) {
                (Ok(typed), Some(type_), Some(attributes), Ok(())) => match &attributes.log {
                    Some((node, logs)) => crate::definitions::logs_declared::declared(
                        check,
                        (*node, logs),
                        (reserved, type_),
                        first,
                    )
                    .map(|()| typed),
                    None => Ok(typed),
                },
                (declared, ..) => declared,
            };
            let member = match type_ {
                Some(type_) => {
                    decide_by_type(&mut check.checker.rules, reserved, type_);
                    Some(reserved)
                }
                None => {
                    match check.checker.rules.failed(reserved) {
                        // It was declared at no type, and no name binds it.
                        luminus_rules::FailedMember::KeepsItsType
                        | luminus_rules::FailedMember::HasNoType => None,
                    }
                }
            };
            // What the role reads of the type is read where the declaration
            // ends; what it reads of the body or the constructors, where
            // the definition gives them.
            if let (Some(member), Some((role, node))) = (member, role) {
                check
                    .statement_owed
                    .role(RoleOwed::Declared(role, node), member);
            }
            let ahead = ahead
                .with_role(role.map(|(role, node)| (role, check.checker.here.place(at_node(node)))))
                .with_class_refused(class_refused);
            // An attribute that failed is said, and the declaration
            // stands with its type, which its definition is checked
            // against: the two are two places.
            if let Err(stop) = placed {
                luminus_checker_report::blame::blamed(&mut check.checker, stop, at_name(name))?;
            }
            // An instance counts from the declaration on. Where its
            // attribute does not fit, that is said as above, and the
            // declaration stands with its type.
            let outcome = match declared {
                Ok(_) => match state_instance(check, instance, name, member, Ok(())) {
                    Ok(()) => Ok(()),
                    Err(stop) => luminus_checker_report::blame::blamed(
                        &mut check.checker,
                        stop,
                        at_name(name),
                    ),
                },
                Err(stop) => state_instance(check, instance, name, member, Err(stop)),
            };
            check.checker.members.name_own(
                written,
                Own {
                    statement: index,
                    member,
                    defined: member.is_none(),
                    ahead,
                },
            );
            exports.push(export(written, public, member));
            untyped(&mut check.checker, &mut check.block_owed, written, outcome)
        }
        StatementForm::External {
            attributes,
            name,
            public,
            declared_type,
            symbol,
        } => {
            let attributes = luminus_checker_state::attributes::read(
                &mut check.checker,
                attributes,
                luminus_checker_state::attributes::Target::External,
                luminus_checker_state::attributes::Ahead::default(),
            );
            let written = new_name(&mut check.checker, name)?;
            let attributes = match attributes {
                Ok(attributes) => attributes,
                Err(stop) => {
                    // It failed and left no type: its name is bound to
                    // nothing.
                    exports.push(export(written, public, None));
                    return Err(stop);
                }
            };
            // A mark before the type says how the name holds the value.
            let (mark, constant, unmarked) =
                crate::construction::constructors::marked_type(check, declared_type);
            if constant {
                return Err(check.checker.error_found_by(
                    Code::MarkDoesNotFit,
                    "values.md#constants-and-keys",
                    luminus_checker_state::checker::node(declared_type),
                    Message::new("a declared value is no key: `constant` stands at the head of the type of a binder or of a result"),
                ));
            }
            let declared = declared(check, unmarked, TypeEnds::Alone(first), None).and_then(
                |(typed, type_)| {
                    let what = top_level_class(check.checker(), type_, true, mark, declared_type)?;
                    luminus_checker_state::attributes::placed(
                        &mut check.checker,
                        &attributes,
                        &what,
                    )?;
                    let stated = luminus_checker_state::attributes::stated_of_external(
                        &mut check.checker,
                        &attributes,
                        type_,
                    )?;
                    Ok((typed, type_, stated))
                },
            );
            let (member, declared) = match declared {
                Ok((typed, type_, stated)) => {
                    let member = reserve(&mut check.checker, at_name(name));
                    let variadic = crate::functions::signatures::variadic_place(check, unmarked);
                    check
                        .checker
                        .rules
                        .declare_external(member, &typed, mark, variadic, stated)?;
                    luminus_checker_asking::crossing::declared(
                        &mut check.asking(),
                        (member, name, symbol),
                        unmarked,
                        type_,
                        variadic,
                    )?;
                    (Some(member), Ok((typed, type_)))
                }
                Err(stop) => (None, Err(stop)),
            };
            let declared = declared.and_then(|(_, type_)| match (&attributes.log, member) {
                (Some((node, logs)), Some(member)) => crate::definitions::logs_declared::declared(
                    check,
                    (*node, logs),
                    (member, type_),
                    first,
                ),
                _ => Ok(()),
            });
            let declared = declared.and_then(|()| state_role(check, attributes.role, member));
            let declared = state_instance(check, attributes.instance, name, member, declared);
            exports.push(export(written, public, member));
            untyped(&mut check.checker, &mut check.block_owed, written, declared)
        }
        StatementForm::Definition {
            attributes,
            name,
            public,
            declared_type,
            value,
        } => {
            let written = statement.text(name);
            let ahead = check
                .checker
                .members
                .own()
                .get(written)
                .copied()
                .filter(|own| !own.defined);
            let (class, form) = match marking(statement, value) {
                Marking::Type(class, operand) => (Some(class), operand),
                Marking::Plain
                | Marking::Sort(..)
                | Marking::Kind(..)
                | Marking::Constant(_)
                | Marking::Holding { .. } => (None, value),
            };
            let is_type = statement.expression(form).inductive_type().is_some();
            let target = luminus_checker_state::attributes::Target::definition(statement, value);
            // An attribute written before the forward declaration too is
            // written twice.
            let before = ahead.map_or_else(Default::default, |own| own.ahead);
            let attributes = match luminus_checker_state::attributes::read(
                &mut check.checker,
                attributes,
                target,
                before,
            ) {
                Ok(attributes) => attributes,
                // The definition failed, and its declaration keeps
                // its type.
                Err(stop) if let Some(own) = ahead => {
                    check.checker.members.name_own(
                        written,
                        Own {
                            defined: true,
                            ..own
                        },
                    );
                    if let Some(member) = own.member {
                        failed_named(&mut check.checker, exports, written, member);
                    }
                    return Err(stop);
                }
                Err(stop) => {
                    // It failed and left no type: its name is bound to
                    // nothing.
                    let written = new_name(&mut check.checker, name)?;
                    check.checker.members.name_own(
                        written,
                        Own {
                            statement: index,
                            member: None,
                            defined: true,
                            ahead: luminus_checker_state::attributes::Ahead::default(),
                        },
                    );
                    exports.push(export(written, public, None));
                    return Err(stop);
                }
            };
            let tag = attributes
                .tag
                .or_else(|| before.tag.map(|width| (width, value)));
            if let Some(ahead) = ahead {
                // What the attributes of the declaration read is read here.
                luminus_checker_state::attributes::carried(&mut check.checker, before);
                // The export is that of the declaration, and the name is
                // `public` where either says so.
                let member = ahead
                    .member
                    .expect("a declaration with a type waits for its body");
                if let Some(export) = exports.iter_mut().find(|export| export.name == written) {
                    export.public |= public;
                }
                let own = *check
                    .checker
                    .members
                    .own()
                    .get(written)
                    .expect("the declaration is there");
                check.checker.members.name_own(
                    written,
                    Own {
                        defined: true,
                        ..own
                    },
                );
                if !is_type {
                    if let Some(written_type) = declared_type
                        && let Err(stop) = declaration_converts(
                            check,
                            member,
                            written_type,
                            TypeEnds::BeforeItsValue,
                        )
                    {
                        failed_named(&mut check.checker, exports, written, member);
                        return Err(stop);
                    }
                    let outcome = define_ahead(check, (member, before.class_refused), value, first)
                        .and_then(|(declared, given)| {
                            luminus_checker_state::attributes::placed(
                                &mut check.checker,
                                &attributes,
                                &declared,
                            )?;
                            Ok(given)
                        });
                    let given = match outcome {
                        Ok(given) => given,
                        Err(stop) => {
                            // It keeps its declared type, and is assumed.
                            failed_named(&mut check.checker, exports, written, member);
                            return Err(stop);
                        }
                    };
                    defined_ahead(&mut check.statement_owed, before, member, given);
                    return Ok(());
                }
                // A `type` declared ahead is the member its declaration
                // made, so what mentioned it before mentions the type, and
                // it stands at the type declared, which a type its
                // definition writes converts with.
                let outcome = match declared_type {
                    Some(written_type) => {
                        declaration_converts(check, member, written_type, TypeEnds::BeforeItsValue)
                    }
                    None => Ok(()),
                }
                .and_then(|()| {
                    let Some(type_) = check
                        .checker
                        .rules
                        .writer()
                        .declaration(member)
                        .and_then(Declaration::declared)
                    else {
                        return Err(Wrong::malformed().into());
                    };
                    let environment = check.checker.rules.writer().environment_now();
                    Ok(check.checker.rules.evaluate(type_, environment)?)
                });
                let mut constructors = Vec::new();
                let outcome = outcome.and_then(|declared| {
                    let at = declared_type.map_or(at_name(name), at_node);
                    type_definition(
                        check,
                        (name, class, form, tag),
                        first,
                        &mut constructors,
                        (Some(member), Some((declared, at))),
                    )
                });
                let given = match outcome {
                    Ok(given) => given,
                    Err(stop) => {
                        failed_named(&mut check.checker, exports, written, member);
                        return untyped(
                            &mut check.checker,
                            &mut check.block_owed,
                            written,
                            Err(stop),
                        );
                    }
                };
                defined_ahead(&mut check.statement_owed, before, member, given);
                return untyped(&mut check.checker, &mut check.block_owed, written, Ok(()));
            }
            let written = new_name(&mut check.checker, name)?;
            if is_type {
                // The type it declares, at which its former stands: the
                // member is declared at it before its former is, as one
                // declared ahead is.
                let declared = declared_type
                    .map(|node| {
                        let (typed, type_) = declared(check, node, TypeEnds::BeforeItsValue, None)?;
                        let member = reserve(&mut check.checker, at_name(name));
                        check.checker.rules.declare(member, &typed)?;
                        Ok::<_, Stop>((member, (type_, at_node(node))))
                    })
                    .transpose();
                let mut constructors = Vec::new();
                let outcome = declared.and_then(|declared| {
                    type_definition(
                        check,
                        (name, class, form, tag),
                        first,
                        &mut constructors,
                        (
                            declared.map(|(member, _)| member),
                            declared.map(|(_, at)| at),
                        ),
                    )
                });
                let member = check.checker.scope.self_type();
                let outcome = outcome.and_then(|_given| match (&attributes.log, member) {
                    (Some((node, logs)), Some(member)) => {
                        let type_ = luminus_checker_asking::log_entries::former_type(
                            &mut check.asking(),
                            member,
                        )?;
                        crate::definitions::logs_declared::declared(
                            check,
                            (*node, logs),
                            (member, type_),
                            first,
                        )
                    }
                    _ => Ok(()),
                });
                let outcome = outcome.and_then(|()| state_role(check, attributes.role, member));
                check.checker.members.name_own(
                    written,
                    Own {
                        statement: index,
                        member,
                        defined: true,
                        ahead: luminus_checker_state::attributes::Ahead::default(),
                    },
                );
                exports.push(export(written, public, member));
                return untyped(&mut check.checker, &mut check.block_owed, written, outcome);
            }
            let mut member = None;
            let outcome = definition(check, name, declared_type, value, first, &mut member)
                .and_then(|declared| {
                    luminus_checker_state::attributes::placed(
                        &mut check.checker,
                        &attributes,
                        &declared,
                    )
                });
            if let (Ok(()), Some(member), Some((role, node))) = (&outcome, member, attributes.role)
            {
                check
                    .statement_owed
                    .role(RoleOwed::Whole(role, node), member);
            }
            let outcome = match (outcome, member) {
                (Err(stop), Some(failed)) => {
                    // It keeps its declared type, and is assumed; where
                    // its type was left for its value to fill, it has
                    // none, and what mentions it is not checked.
                    member = check.checker.rules.failed(failed).named(failed);
                    Err(stop)
                }
                (outcome, _) => outcome,
            };
            let outcome = state_instance(check, attributes.instance, name, member, outcome);
            check.checker.members.name_own(
                written,
                Own {
                    statement: index,
                    member,
                    defined: true,
                    ahead: luminus_checker_state::attributes::Ahead::default(),
                },
            );
            exports.push(export(written, public, member));
            untyped(&mut check.checker, &mut check.block_owed, written, outcome)
        }
        StatementForm::Write { .. } | StatementForm::Expression(_) | StatementForm::Error => {
            Err(not_built(
                &mut check.checker,
                statement.root(),
                "this statement at the top of a file",
                "syntax.md#definitions",
            )
            .into())
        }
    }
}

/// A pattern on a module at the top level: each entry binds a name of
/// the file to the field of that name, `name = other` binding `other`,
/// and `public` before an entry exports the name the file binds
/// (`language/syntax.md`, Modules and visibility). An entry that names
/// no `public` field binds its name to nothing, so that what mentions it
/// is not checked.
fn module_pattern<'s>(
    check: &mut Walking<'s>,
    exports: &mut Vec<Export>,
    pattern: Node,
    value: Node,
) -> Stopping<()> {
    let (statement, index) = (
        check.checker.here.statement(),
        check.checker.here.statement_index(),
    );
    let no_module = |check: &mut Walking<'s>| {
        check.checker.error_found_by(
            Code::StatementNotAllowedHere,
            "syntax.md#modules-and-visibility",
            at_node(value),
            Message::new("bind a module, or take the value apart inside a body"),
        )
    };
    let Some(fields) = statement.pattern(pattern).on_module() else {
        return Err(no_module(check));
    };
    let Some(Stands::Module(module)) = stands_for(&mut check.checker, value)? else {
        return Err(no_module(check));
    };
    let mut outcome = Ok(());
    for entry in fields {
        let entry = statement.entry(entry);
        let Some(bound) = statement.pattern(entry.value).bare() else {
            outcome = Err(check.checker.error_found_by(
                Code::StatementNotAllowedHere,
                "syntax.md#modules-and-visibility",
                at_node(entry.value),
                Message::new("an entry of a pattern on a module is `name` or `name = other`"),
            ));
            continue;
        };
        let field = entry.name.unwrap_or(bound);
        let twice = exports
            .iter()
            .any(|export| export.statement == index && export.name == statement.text(bound));
        let written = match new_name(&mut check.checker, bound) {
            Ok(_) if twice => {
                outcome = Err(check.checker.error_found_by(
                    Code::NameDefinedTwice,
                    "syntax.md#modules-and-visibility",
                    at_name(bound),
                    Message::new("`{name}` is bound twice by this pattern")
                        .with("name", Named::Text(statement.text(bound).to_owned())),
                ));
                continue;
            }
            Ok(written) => written,
            Err(stop) => {
                outcome = Err(stop);
                continue;
            }
        };
        let stands = match module.field(statement.text(field)) {
            (Found::Public, Some(stands)) => stands.clone(),
            (found, _) => {
                outcome = Err(no_field(&mut check.checker, module, field, found));
                Stands::Failed(Failure {
                    module: Arc::from(check.checker.members.names().header().name.as_str()),
                    statement: index,
                })
            }
        };
        exports.push(Export {
            name: written.to_owned(),
            statement: index,
            public: entry.public,
            gives: Gives::Alias(stands),
        });
    }
    outcome
}

/// States the `budget(n)` of the statement on what it declared from
/// `declared` on and on the member it defined, which the rules read.
pub(crate) fn state_budget(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    statement_walk: &mut crate::walk::statement::StatementWalk<'_>,
    declared: usize,
) {
    let writer = &mut check.rules;
    let Some(budget) = check.here.statement_facts().budget() else {
        return;
    };
    let members: Vec<Member> = writer
        .writer()
        .members()
        .skip(declared)
        .take(check.members.places().len() - declared)
        .collect();
    for member in members.into_iter().chain(statement_walk.defining()) {
        writer.state_budget(member, budget);
    }
}

/// Puts a declaration written `#[instance]` in the table of instances at
/// its slot (`language/tokens.md`, The table of instances), whether its
/// definition stood or failed: a failed one keeps its declared type, and
/// is assumed there, so no other instance takes its place. The slot is
/// read off the result of its type, past the binders of a function type:
/// a trait at a type whose head is a declared former, LUS1015 otherwise.
/// The declaration stands in the module of the trait or of the former,
/// LUS1015 otherwise, and a second one at a slot is LUS1007. One whose
/// type failed has no slot and is kept by its name: a hole that finds no
/// instance rests on it (`luminus_checker_state`, `resolve.rs`, `Members::instance`).
///
/// Time: the binders of the type, and three lookups.
fn state_instance(
    check: &mut Walking<'_>,
    attribute: Option<Node>,
    name: luminus_abstract_syntax::Name,
    member: Option<Member>,
    outcome: Stopping<()>,
) -> Stopping<()> {
    let Some(node) = attribute else {
        return outcome;
    };
    let Some(member) = member else {
        let written = check.checker.here.statement().text(name);
        let statement = check.checker.here.statement_index();
        check.checker.members.instance_failed(written, statement);
        return outcome;
    };
    // The slot is read where the definition ends (`language/tokens.md`,
    // The table of instances): a head that waits here is owed to the end
    // of the statement.
    if let AnswerOrWait::Waits(_) = instance_stated(check, node, member)? {
        check.statement_owed.instance(node, member);
    }
    outcome
}

/// An instance whose slot waited where it was written, read where its
/// statement ends: a head still open there is LUS2002 for its unknown, as
/// any unknown the end of a definition leaves.
pub(crate) fn instance_owed(check: &mut Walking<'_>, node: Node, member: Member) -> Stopping<()> {
    match instance_stated(check, node, member)? {
        AnswerOrWait::Answer(()) => Ok(()),
        AnswerOrWait::Waits(on) => Err(luminus_checker_asking::unify::cannot_infer(
            check.asking().checker,
            on,
        )),
    }
}

/// The slot of an instance, read off its declared type, and the instance
/// stated there; the unknown its head waits on, where it does.
fn instance_stated(
    check: &mut Walking<'_>,
    node: Node,
    member: Member,
) -> Stopping<AnswerOrWait<()>> {
    let does_not_fit = |check: &mut Walking<'_>, text: &'static str| {
        check.checker.error_found_by(
            Code::AttributeDoesNotFit,
            "tokens.md#traits-and-instances",
            at_node(node),
            Message::new(text),
        )
    };
    let declared = check
        .typing()
        .declared_type_of(luminus_rules::terms::Target::Own(member))?;
    // Read past the binders of each function type to the judgment or the
    // trait it gives.
    let read = check.read_goal_head(
        declared,
        &mut |check, function| {
            let mut telescope = check.checker.rules.converting().telescope(function)?;
            for _ in 0..telescope.count() {
                check.checker.rules.converting().bind(&mut telescope)?;
            }
            Ok::<_, luminus_checker_state::checker::Stop>(Some(
                check.checker.rules.converting().result(&telescope)?,
            ))
        },
        &mut |check, head| Ok(check.checker.rules.converting().judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_rules::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_rules::GoalHead::Result(result) => result,
        luminus_rules::GoalHead::Waits(_) => declared,
    };
    // The slot of an instance is read where its declaration stands, at the
    // top level, which names its trait and its former as written: a type
    // whose head waits there names neither.
    let slot = match Waited::keeping(luminus_checker_asking::instances::slot_of(
        check.asking().checker,
        type_,
    )) {
        Ok(AnswerOrWait::Answer(slot)) => slot,
        Ok(AnswerOrWait::Waits(on)) => return Ok(AnswerOrWait::Waits(on)),
        Err(ended) => return Err(ended.into()),
    };
    let slot = match slot {
        Some(slot) => slot,
        None => {
            return Err(does_not_fit(
                check,
                "`instance` stands before a definition or an `external` whose type is a trait at a type whose head is a declared former",
            ));
        }
    };
    let names = check.checker.members.names();
    let own = |address: usize| address == 0 || names.holds(address);
    if !own(slot.0.0) && !own(slot.1.0) {
        return Err(does_not_fit(
            check,
            "an instance is declared in the module of its trait or in the module of its former",
        ));
    }
    if check.checker.members.declares_instance(slot) || names.instances().contains_key(&slot) {
        return Err(check.checker.error_found_by(
            Code::NameDefinedTwice,
            "tokens.md#traits-and-instances",
            at_node(node),
            Message::new("this module declares the instance of this trait at this former twice"),
        ));
    }
    // An instance the rules read is stated so, and the rules check
    // it: of a judgment (`Known::Instance`), which the walk of a type asks
    // by the former (`Check::instance_at`), and of `View`
    // (`Known::ViewOf`), which the row of `Equal` asks by the former.
    let ((trait_block, trait_member), (former_block, former_member)) = slot;
    let trait_ = trait_known(&mut check.checker, trait_block, trait_member);
    let judgment = trait_.and_then(luminus_rules::terms::Judgment::instanced_by);
    if (judgment.is_some() || trait_ == Some(Known::View))
        && check.checker.rules.writer().known(member).is_none()
    {
        let mut target =
            |address: usize, member: Member| -> Stopping<luminus_rules::terms::Target> {
                Ok(match address {
                    0 => luminus_rules::terms::Target::Own(member),
                    address => {
                        let writer = &mut check.checker.rules;
                        let Some(block) = check.checker.members.block_at(address) else {
                            return Err(luminus_rules::Wrong::malformed().into());
                        };
                        writer.import(block, member)
                    }
                })
            };
        let former = target(former_block, former_member)?;
        let known = match judgment {
            Some(judgment) => Known::Instance { judgment, former },
            None => Known::ViewOf {
                view: target(trait_block, trait_member)?,
                former,
            },
        };
        if check
            .checker
            .rules
            .state_known(member, Some(known))
            .refused_as_none()?
            .is_none()
        {
            return Err(does_not_fit(
                check,
                "this instance does not have the shape the rules read it by",
            ));
        }
    }
    check.checker.members.instance_declared(slot, member);
    Ok(AnswerOrWait::Answer(()))
}

/// The name the rules know a member to be, of the block in work where
/// its address is zero.
fn trait_known(
    check: &mut Checker<'_>,
    address: usize,
    member: Member,
) -> Option<luminus_rules::terms::Known> {
    use luminus_rules::terms::Read as _;
    match address {
        0 => check.rules.writer().known(member),
        address => check.members.block_at(address)?.known(member),
    }
}

/// Fails a member its declaration named ahead: it keeps the type it was
/// declared at, or, where it has none, its name and its export are bound
/// to nothing, so what mentions it is not checked.
fn failed_named<'s>(
    check: &mut Checker<'s>,
    exports: &mut [Export],
    written: &'s str,
    member: Member,
) {
    match check.rules.failed(member) {
        luminus_rules::FailedMember::KeepsItsType => {}
        luminus_rules::FailedMember::HasNoType => {
            if let Some(own) = check.members.own().get(written).copied() {
                check.members.name_own(
                    written,
                    Own {
                        member: None,
                        ..own
                    },
                );
            }
            for export in exports.iter_mut().filter(|export| export.name == written) {
                export.gives = Gives::Own(None);
            }
        }
    }
}

/// Lists a definition that failed for a name with no type as not checked.
fn untyped(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    block_owed: &mut crate::definitions::block::BlockOwed,
    name: &str,
    outcome: Stopping<()>,
) -> Stopping<()> {
    luminus_checker_state::roles::rows_told(check);
    match (outcome, check.here.statement_facts().mentions_untyped()) {
        (Err(stop), Some((mentions, failure))) => {
            block_owed.not_checked(NotChecked {
                name: name.to_owned(),
                mentions: (*mentions).to_owned(),
                statement: check.here.statement_index(),
                failure: failure.clone(),
            });
            Err(stop)
        }
        (outcome, _) => outcome,
    }
}

/// What the definition of a forward declaration is, as far as its form
/// shows, for the attributes of the declaration: the first definition of
/// the name after it, which its file holds. O(the statements between the
/// two).
fn definition_target(
    here: &luminus_checker_state::here::StatementInWork<'_>,
    name: &str,
) -> luminus_checker_state::attributes::Target {
    let after = here.statement_index() as usize + 1;
    let statements = here.statements();
    statements[after.min(statements.len())..]
        .iter()
        .find_map(
            |statement| match statement.statement(statement.root()).declaring() {
                Some(Declaring::Definition {
                    name: defined,
                    value,
                    ..
                }) if statement.text(defined) == name => Some(
                    luminus_checker_state::attributes::Target::definition(*statement, value),
                ),
                Some(
                    Declaring::Definition { .. }
                    | Declaring::Declaration { .. }
                    | Declaring::External { .. },
                )
                | None => None,
            },
        )
        .unwrap_or(luminus_checker_state::attributes::Target::Definition {
            function: false,
            type_: false,
        })
}

/// What a declaration is by its type, for the place of its attributes.
fn declared_kind(
    rules: &mut luminus_rules::Check<'_>,
    type_: Value,
) -> Stopping<luminus_rules::Declared> {
    Ok(rules.typing().declared_class(type_, false, None)?)
}
