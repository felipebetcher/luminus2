//! The entries of a call, read against the binders of its callee
//! (`language/syntax.md`, Application). A call, a constructor, a tuple, a
//! lambda and a pattern read their entries here, so the rule has one text.
//!
//! **Which binder an entry fills.** `name = e` fills the binder of that
//! name. A bare name fills the written binder of its name where the callee
//! is counted, and where it is the one entry of a constructor or of a
//! tuple. Every other entry goes by position: it fills the written binders
//! that are still open, in the order of the declaration. So entries
//! written the other way are read as if written so, and the class of the
//! callee decides only what a bare name means. A binder is written where
//! it has no default, and implicit where it has one; a bare name never
//! fills an implicit binder.
//!
//! **A binder with no entry** at a call is found: it becomes an unknown
//! that carries its name and its default, which the end of its statement
//! reads (`unify.rs`). A written binder that runs is never found, and
//! leaving it out is refused here. A token is an unknown that no
//! comparison solves: the search fills it.
//!
//! Time: O(the entries and the binders). A name is found among the
//! binders by a scan, and by a map where the binders are many. Space: one
//! slot for each binder.

use std::collections::HashMap;

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{
    Argument, Asked, DefaultShape, Expected, Held, Parameter, Refusal, Sign, Standing, Typed,
};
use luminus_syntax::{Expression, Node, Pattern, Statement, Token};
use luminus_terms::{Class, Unknown};

use crate::elaboration::{Ck, Elab, node as at_node, token as at_token};
use crate::expression::check_against;
use crate::unknowns::Role;

/// What the entries are applied to, for what a bare name means.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Callee {
    /// A function that runs or is tracked, or a constructor or a tuple of
    /// a type that is not of class `ghost`: a bare name is the binder of
    /// that name.
    Counted,
    /// An erased function, a type former, or a constructor or a tuple of
    /// a type of class `ghost`: a bare name goes by position.
    Erased,
}

/// What the entries of a list are: values, or patterns.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Entries {
    Values,
    Patterns,
}

/// The name an entry is, where it is a bare name.
fn bare(statement: Statement<'_>, entries: Entries, value: Node) -> Option<Token> {
    match entries {
        Entries::Values => match statement.expression(value) {
            Expression::Name(name) => Some(name),
            _ => None,
        },
        Entries::Patterns => match statement.pattern(value) {
            Pattern::Name(name) => Some(name),
            _ => None,
        },
    }
}

/// How many binders a scan for a name is taken over a map for.
const SCANNED: usize = 8;

/// The node of the entry of each binder, in the order of the binders;
/// none for a binder the list leaves out. `one_names` says a single bare
/// name is the binder of that name whatever the callee, as it is for a
/// constructor and a tuple.
pub(crate) fn read_entries(
    check: &mut Ck<'_>,
    node: Node,
    entries: impl Iterator<Item = Node>,
    signs: &[Sign],
    callee: Callee,
    kind: Entries,
    one_names: bool,
) -> Elab<Vec<Option<Node>>> {
    let statement = check.run().statement;
    let entries: Vec<Node> = entries.collect();
    let by_name: Option<HashMap<&str, usize>> = (signs.len() > SCANNED).then(|| {
        let mut map = HashMap::with_capacity(signs.len());
        for (position, sign) in signs.iter().enumerate().rev() {
            if let Some(name) = &sign.name {
                map.insert(name.as_str(), position);
            }
        }
        map
    });
    let find = |written: &str| match &by_name {
        Some(map) => map.get(written).copied(),
        None => signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(written)),
    };
    let names_bare = callee == Callee::Counted || (one_names && entries.len() == 1);
    let mut filled: Vec<Option<Node>> = vec![None; signs.len()];
    let mut by_position = Vec::new();
    for &entry in &entries {
        let form = statement.entry(entry);
        if let Some(name) = form.name {
            let written = statement.token_text(name);
            match find(written) {
                None => {
                    return Err(check.run_mut().error(
                        Code::NoBinderOfThatName,
                        at_token(name),
                        Message::new("no binder is named `{name}`")
                            .with("name", Named::Text(written.to_owned())),
                    ));
                }
                Some(position) if filled[position].is_some() => {
                    return Err(check.run_mut().error(
                        Code::EntryMissingOrGivenTwice,
                        at_token(name),
                        Message::new("`{name}` is given twice")
                            .with("name", Named::Text(written.to_owned())),
                    ));
                }
                Some(position) => filled[position] = Some(form.value),
            }
            continue;
        }
        let named = bare(statement, kind, form.value)
            .filter(|_| names_bare)
            .and_then(|name| find(statement.token_text(name)))
            .filter(|&position| {
                signs[position].asked == Asked::Written && filled[position].is_none()
            });
        match named {
            Some(position) => filled[position] = Some(form.value),
            None => by_position.push(form.value),
        }
    }
    let mut by_position = by_position.into_iter();
    for (slot, sign) in filled.iter_mut().zip(signs) {
        if slot.is_none() && sign.asked == Asked::Written {
            *slot = by_position.next();
        }
    }
    if by_position.next().is_some() {
        let written = signs
            .iter()
            .filter(|sign| sign.asked == Asked::Written)
            .count();
        return Err(check.run_mut().error(
            Code::WrongNumberOfArguments,
            at_node(node),
            Message::new("more entries by position than written binders: {count} are asked")
                .with("count", Named::Count(written as u64)),
        ));
    }
    Ok(filled)
}

/// The argument of a binder of a call, a constructor or a tuple: its
/// entry against the type of the binder, or what stands for a binder left
/// out. The term is kept for the application, and the answer is its
/// value.
pub(crate) fn argument(
    check: &mut Ck<'_>,
    call: Node,
    entry: Option<Node>,
    parameter: Parameter<Unknown>,
    sign: &Sign,
) -> Elab<Argument<Unknown>> {
    match entry {
        // A `_` given to a token, or to a binder given last, is left out.
        Some(entry)
            if matches!(check.run().statement.expression(entry), Expression::Hole)
                && (crate::tokens::goes_last(check, parameter.position)
                    || one_token(check, &parameter)?) =>
        {
            left_out(check, entry, parameter, sign)
        }
        Some(entry) => {
            let began = check.began();
            let typed = check_against(check, entry, parameter.expected)?;
            // An argument that gives a new value is bound in front of the
            // statement, and its name is given.
            Ok(Argument::Given(crate::front::named(
                check, entry, &began, typed,
            )?))
        }
        None => left_out(check, call, parameter, sign),
    }
}

/// Whether a binder is a token of one value, which a call that leaves it
/// out gives last, for the search to find once the call's other
/// arguments are walked.
fn one_token(check: &mut Ck<'_>, parameter: &Parameter<Unknown>) -> Elab<bool> {
    if parameter.erased {
        return Ok(false);
    }
    match check.class_of(parameter.expected.type_()) {
        Ok(class) => Ok(class.token
            && class.in_program == luminus_kernel::Answer::No
            && class.used_once == luminus_kernel::Answer::Yes),
        Err(Refusal::Stuck(_)) => Ok(false),
        Err(Refusal::Wrong(wrong)) => Err(wrong.into()),
    }
}

/// What stands for a binder a call leaves out: an unknown of its type,
/// which carries what the end of the statement needs to fill it. A written
/// binder that runs is refused.
fn left_out(
    check: &mut Ck<'_>,
    call: Node,
    parameter: Parameter<Unknown>,
    sign: &Sign,
) -> Elab<Argument<Unknown>> {
    let held = if parameter.erased {
        Ok(Held::Ghost)
    } else {
        check.held(parameter.mark, parameter.expected.type_(), Held::Linear)
    };
    let name = sign.name.clone();
    let default = match parameter.default {
        DefaultShape::Given(default) => Some(default),
        DefaultShape::Written | DefaultShape::Found => None,
    };
    // What the call gives last: a token of one value, searched for once
    // the other arguments are walked, and the binders its type reads,
    // made then, so that they stand after its moves.
    if crate::tokens::goes_last(check, parameter.position) {
        if parameter.before {
            crate::tokens::search_call(check, call)?;
            return Ok(Argument::Last);
        }
        if !parameter.last {
            if matches!(held, Ok(Held::Tracked)) {
                crate::tokens::asked_last(check, parameter.position, parameter.expected.type_());
            }
            return Ok(Argument::Last);
        }
        if let Some(found) = crate::tokens::answered_last(check, call, parameter, name.clone())? {
            return Ok(Argument::Given(found));
        }
    }
    let role = match held {
        Ok(Held::Tracked) => Role::Token {
            name,
            later: check.later(),
        },
        Ok(Held::Free | Held::Linear) if sign.asked == Asked::Written => {
            return Err(check.run_mut().error(
                Code::WrongNumberOfArguments,
                at_node(call),
                Message::new("`{name}` runs, and no entry gives it")
                    .with("name", Named::Text(name.unwrap_or_default())),
            ));
        }
        // A default on a binder that runs is refused where it is
        // declared.
        Ok(_) => Role::Binder {
            name,
            default,
            owed: None,
        },
        Err(Refusal::Stuck(_)) => Role::Binder {
            name,
            default,
            owed: (sign.asked == Asked::Written)
                .then_some((parameter.mark, parameter.expected.type_())),
        },
        Err(Refusal::Wrong(wrong)) => return Err(wrong.into()),
    };
    Ok(Argument::Given(
        crate::expression::unknown_at(check, parameter.expected, at_node(call), role)?.1,
    ))
}

/// A `_` in the place of an expression: an unknown, where it stands in an
/// erased position or is given to a binder that does not run; a place the
/// search fills, where it is given to a token; refused where a value of
/// the program is asked (`language/syntax.md`, Holes). `expected` is its
/// type, where one is known.
pub(crate) fn hole(
    check: &mut Ck<'_>,
    node: Node,
    expected: Option<Expected<Unknown>>,
) -> Elab<Typed<Unknown>> {
    // A `_` of a signature is the binder made for it.
    let run = check.run_mut();
    let of_signature = run
        .of_statement
        .signature_holes
        .iter()
        .rev()
        .find(|(hole, _, _)| *hole == node)
        .copied();
    if let Some((_, _, local)) = of_signature {
        let typed = check.variable(luminus_kernel::Fresh::NEW, local)?;
        return match expected {
            Some(expected) => crate::expression::checked(check, node, typed, expected),
            None => Ok(typed),
        };
    }
    let held = match check.standing() {
        Standing::Erased => Ok(Held::Ghost),
        Standing::Held {
            type_,
            mark,
            inside,
        } => check.held(mark, type_, inside),
        Standing::Result { type_ } => check.held(None, type_, Held::Linear),
        // The type found for the value says how it is held: where it
        // runs, nothing but a written value fixes it.
        Standing::Untyped => Ok(Held::Ghost),
        // The checker computes it: what it finds is closed.
        Standing::Constant { .. } => Ok(Held::Ghost),
    };
    let owed = |check: &Ck<'_>| match check.standing() {
        Standing::Held { type_, mark, .. } => Some((mark, type_)),
        Standing::Result { type_ } => Some((None::<Class>, type_)),
        Standing::Erased | Standing::Untyped | Standing::Constant { .. } => None,
    };
    let role = match held {
        Ok(Held::Ghost) => Role::Hole { owed: None },
        Ok(Held::Tracked) => Role::Token {
            name: None,
            later: check.later(),
        },
        Ok(Held::Free | Held::Linear) => {
            return Err(check.run_mut().error(
                Code::HoleInRuntimePosition,
                at_node(node),
                Message::new("a value of the program is asked here: write it"),
            ));
        }
        Err(Refusal::Stuck(_)) => Role::Hole { owed: owed(check) },
        Err(Refusal::Wrong(wrong)) => return Err(wrong.into()),
    };
    let expected = match expected {
        Some(expected) => expected,
        None => {
            let type_ = crate::expression::unknown_type(check, at_node(node))?;
            check.as_expected(&type_)?
        }
    };
    Ok(crate::expression::unknown_at(check, expected, at_node(node), role)?.1)
}
