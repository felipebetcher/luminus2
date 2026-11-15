//! What a request is and which candidates answer it: the former of its
//! type and the arguments the search reads by their type, the tokens of
//! the scope by head and by the root of their address, and the comparison
//! of two arguments, by conversion and then by decided equality.

use super::*;

/// The former of a token type and its arguments, with the role of each
/// the search reads; none where the type is not known yet to be one.
pub(super) fn read(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<Asked>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, arguments), forced) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some(head) = crate::unify::head_of(check, forced)? else {
        return Ok(None);
    };
    let mut values = Vec::new();
    if let Some(arguments) = arguments {
        for position in 0..arguments.count() {
            values.push(check.argument_at(arguments, position)?);
        }
    }
    let (mut roles, mut address_type) = (Roles::default(), None);
    if values.is_empty() {
        return Ok(Some(Asked {
            head,
            arguments: values,
            roles,
            address_type,
        }));
    }
    let Some(declared) = check.head_type(forced)? else {
        return Ok(None);
    };
    let mut telescope = check.telescope(declared)?;
    for (position, &value) in values.iter().enumerate() {
        if telescope.given() >= telescope.count() {
            break;
        }
        let binder = check.parameter(&telescope)?;
        if roles.address.is_none() && former_is(check, binder, Role::Pointer)? {
            roles.address = Some(position);
            address_type = Some(binder);
        } else if roles.part.is_none() && former_is(check, binder, Role::Part)? {
            roles.part = Some(position);
        } else if roles.content.is_none() && former_is(check, binder, Role::Content)? {
            roles.content = Some(position);
        }
        check.give(&mut telescope, value)?;
    }
    Ok(Some(Asked {
        head,
        arguments: values,
        roles,
        address_type,
    }))
}

/// Whether an argument of a request is open: an unknown, or a binder of
/// its call given last, which the token found fixes.
pub(super) fn is_open(check: &mut Ck<'_>, value: Value<Unknown>) -> Elab<bool> {
    let forced = check.force(value)?;
    Ok(check.stands_for_last(forced) || check.holds_unknown(value)?)
}

/// Whether a type is an application of the former of the library `name`.
pub(super) fn former_is(check: &mut Ck<'_>, type_: Value<Unknown>, name: Role) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(of, _), _) = check.shape(weak)? else {
        return Ok(false);
    };
    let Some((block, member)) = check.run_mut().role(name) else {
        return Ok(false);
    };
    Ok(of.member == member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block)))
}

/// The address of a token type, where its former has one.
pub(crate) fn address_of(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Elab<Option<Value<Unknown>>> {
    let Some(asked) = read(check, type_)? else {
        return Ok(None);
    };
    Ok(asked.roles.address.map(|at| asked.arguments[at]))
}

/// The tokens of a former in scope, innermost first: those no use on the
/// path to here spent, and those spent with where.
pub(super) fn candidates(check: &mut Ck<'_>, head: (usize, u32)) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let tokens = crate::unify::tokens_here(check, head)?;
    sorted(check, tokens)
}

/// The tokens of a former in scope at the roots of the class of an
/// address (`addresses.rs`), innermost first by root: those no use on the
/// path to here spent, and those spent with where.
pub(super) fn at_class(
    check: &mut Ck<'_>,
    head: (usize, u32),
    address: Value<Unknown>,
) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let roots = match crate::addresses::key(check, head, Some(address))? {
        crate::addresses::Root::Local(root) => crate::addresses::class(check, root)?
            .into_iter()
            .map(crate::addresses::Root::Local)
            .collect(),
        other => vec![other],
    };
    let mut tokens = Vec::new();
    for root in roots {
        tokens.extend(
            crate::unify::tokens_at(check, root)?
                .into_iter()
                .filter(|token| token.head == head),
        );
    }
    sorted(check, tokens)
}

/// Tokens of the scope sorted into those no use on the path to here
/// spent, and those spent with where.
pub(super) fn sorted(
    check: &mut Ck<'_>,
    tokens: Vec<crate::unify::Token>,
) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let (mut live, mut spent) = (Vec::new(), Vec::new());
    let mut by_path = Vec::new();
    for token in tokens {
        // A local a join point, a label or a loop is handed stands for the
        // one outside, which its body reads no more.
        let origin = check.run().origin_of(token.local);
        let innermost = check
            .run()
            .standing_for(origin)
            .is_none_or(|(_, standing)| standing == token.local);
        if !innermost {
            continue;
        }
        // A field of a record a statement opened is the name the
        // statement gave it, used by that name or by the path.
        if let Some(field) = crate::unify::named_field(check, token.local, &token.path)? {
            if let Some(place) = check.spent_through_field(token.local, &token.path) {
                by_path.push((field, place));
            }
            continue;
        }
        // A record opened into names that its value does not name is
        // read through those names.
        if !token.path.is_empty() && check.opened_into_names(token.local) {
            continue;
        }
        let held = Held {
            local: token.local,
            path: token.path,
            type_: token.type_,
        };
        match crate::unify::spent_whole(check, held.local, &held.path, held.type_)? {
            Some(place) => spent.push((held, place)),
            None => live.push(held),
        }
    }
    // A name whose field a use by the path spent is spent there.
    for (field, place) in by_path {
        if let Some(at) = live
            .iter()
            .position(|held| held.local == field && held.path.is_empty())
        {
            spent.push((live.remove(at), place));
        }
    }
    Ok((live, spent))
}

/// The answer of a former with no address: the one candidate each
/// argument of whose type the request fixes is the same, by conversion;
/// the open ones the token fixes.
pub(super) fn by_arguments(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    live: Vec<Held>,
    spent: &[Spent],
) -> Elab<Found> {
    let mut fixed = Vec::with_capacity(asked.arguments.len());
    for &argument in &asked.arguments {
        fixed.push(!is_open(check, argument)?);
    }
    let mut fitting = Vec::new();
    'candidates: for held in live {
        for (position, &argument) in asked.arguments.iter().enumerate() {
            if !fixed[position] {
                continue;
            }
            let theirs = argument_of(check, held.type_, position)?;
            if !check.converts_as_it_stands(theirs, argument)? {
                continue 'candidates;
            }
        }
        fitting.push(held);
    }
    match fitting.len() {
        0 => Ok(Found::Missing(spent.first().and_then(|(_, place)| *place))),
        1 => Ok(Found::Token(fitting.swap_remove(0))),
        _ => Err(several(check, node, fitting.iter())),
    }
}

/// An argument of a token type, by its position.
pub(super) fn argument_of(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    position: usize,
) -> Elab<Value<Unknown>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok(check.argument_at(arguments, position)?)
}

/// Two addresses compared.
pub(super) enum Same {
    /// One converts with the other.
    Converts,
    /// Decided equality proves them the same: the proof.
    Proved(Value<Unknown>),
    Apart,
    /// Neither is proved: what the arithmetic found.
    Doubt(String),
    /// This budget stopped the decision.
    Stopped(Budget),
}

/// Compares the address of a candidate with the one asked: by conversion,
/// then by decided equality, which proves them the same or apart.
pub(super) fn same_address(
    check: &mut Ck<'_>,
    node: Node,
    asked: &Asked,
    theirs: Value<Unknown>,
    address: Value<Unknown>,
) -> Elab<Same> {
    if check.converts_as_it_stands(theirs, address)? {
        return Ok(Same::Converts);
    }
    let Some(of) = asked.address_type else {
        return Ok(Same::Apart);
    };
    // What the decision logs stands nowhere: only its answer is read.
    check
        .apart(|check| decided_address(check, node, of, theirs, address))
        .0
}

/// Two addresses that do not convert, compared by decided equality.
pub(super) fn decided_address(
    check: &mut Ck<'_>,
    node: Node,
    of: Value<Unknown>,
    theirs: Value<Unknown>,
    address: Value<Unknown>,
) -> Elab<Same> {
    let goal = crate::expression::equal_of_role(check, node, [of, theirs, address])?;
    let why = match prove(check, node, goal)? {
        Proved::Yes(proof) => return Ok(Same::Proved(proof)),
        Proved::Stopped(budget) => return Ok(Same::Stopped(budget)),
        Proved::No(why) => why,
    };
    let Some(apart) = crate::contents::library_value(check, Role::Not, &[goal])? else {
        return Ok(Same::Doubt(why));
    };
    Ok(match prove(check, node, apart)? {
        Proved::Yes(_) => Same::Apart,
        Proved::Stopped(budget) => Same::Stopped(budget),
        Proved::No(_) => Same::Doubt(why),
    })
}

/// A goal decided where the search stands.
pub(crate) enum Proved {
    Yes(Value<Unknown>),
    No(String),
    Stopped(Budget),
}

/// Decides a goal quietly, from the hypotheses where the search stands:
/// its proof, or what was found against it.
pub(crate) fn prove(check: &mut Ck<'_>, node: Node, goal: Value<Unknown>) -> Elab<Proved> {
    use crate::deciders::{Failure, Quietly};
    Ok(
        match crate::deciders::quietly(check, goal, Some(at_node(node)), None)? {
            Quietly::Proved(proof) => Proved::Yes(proof),
            Quietly::Failed(Failure::Stopped(budget)) => Proved::Stopped(budget),
            Quietly::Failed(Failure::Refuted { values, .. }) => Proved::No(values),
            Quietly::Open => Proved::No(String::new()),
        },
    )
}
