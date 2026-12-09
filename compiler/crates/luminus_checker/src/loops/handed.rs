//! What a join point, a label or a loop is handed of the locals around
//! it: the values used once that their body reads and every local whose
//! type names one handed, with a name or with none, each found by the
//! local it stands for (`luminus_checker_asking`, `heads.rs`, `Handed`;
//! `Scope::standing_for`), the dependents by an index of the scope
//! (`Dependents`).
//!
//! Time: O(the locals handed and their dependents).

use crate::walk::root::Walking;
use crate::writes::places_of;
use luminus_abstract_syntax::{Node, NodeKind};
use luminus_checker_asking::heads::{Handed, local_of, standing, standing_for};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Reading as _, Stopping};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::{Fresh, Held, Typed, Value};

/// Whether a local is an access to the cell of a local with an address.
/// What a loop hands out is decided where it begins, so the address is
/// read where the step stands, as `with_cells` compares it: a part of the
/// head of a loop around that it rests on is kept
/// (`language/values.md`, The carried type).
pub(crate) fn of_a_cell(check: &mut Walking<'_>, local: luminus_rules::Local) -> Stopping<bool> {
    let type_ = check.checker.rules.local_type(local);
    let Some(address) =
        luminus_checker_tokens::search::address::access_address(check.checker(), type_)?
    else {
        return Ok(false);
    };
    let at = luminus_checker_asking::heads::where_it_stands(check, |check| {
        Ok(check
            .checker
            .rules
            .converting()
            .settled_forced(address)?
            .local())
    })?;
    Ok(at.is_some_and(|at| crate::places::cells::cell_of(&check.cells, at).is_some()))
}

/// Whether a local of the scope holds a value used once.
/// What a loop carries is read where it begins, since its body is read
/// under it (`language/syntax.md`, Application, Unification).
// tidy(forces_wait decided_for_the_block): what a loop carries of the locals around it, read where
// the loop begins (`language/syntax.md`, Unification; `values.md`, `loop`, Tokens)
pub(crate) fn used_once(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    local: luminus_rules::Local,
) -> Stopping<bool> {
    let mark = check.checker.scope.mark_of_local(local);
    let type_ = check.checker.rules.local_type(local);
    luminus_checker_tokens::waits::stages::decided_for_the_block(check, |check| {
        Ok(matches!(
            check
                .checker
                .rules
                .converting()
                .held(mark, type_, Held::Linear)
                .refused_as_none()?,
            Some(Held::Linear | Held::Tracked)
        ))
    })
}

/// The value of a local handed on where the walk stands, typed apart,
/// for a rule that places it.
pub(crate) fn current_standing<'s>(
    check: &mut luminus_checker_state::checker::Checker<'s>,
    origin: luminus_rules::Local,
) -> Stopping<Typed> {
    let local = standing_for(&*check, origin)?;
    Ok(luminus_rules::Typing::part_apart(check, |check| {
        check.typing().variable(Fresh::NEW, local)
    })?)
}

/// The type and the mark of what a part hands on, its binder or field
/// at `position` of a telescope begun at `depth` of the scope: the
/// value of a cell is of the type the cell holds, erased, and the access
/// after it holds that value.
pub(crate) fn handed_type<'s>(
    check: &mut luminus_checker_tokens::view::Tokens<'_, 's>,
    cells: &mut crate::places::cells::Cells,
    carried: &[Handed<'s>],
    index: usize,
    (depth, position): (usize, usize),
) -> Stopping<(Value, Option<luminus_rules::terms::Class>)> {
    let handed = carried[index];
    if handed.cell {
        let held = crate::places::cells::cell_of(&*cells, handed.origin)
            .ok_or(luminus_rules::Wrong::malformed())?
            .held;
        return Ok((held, Some(luminus_rules::terms::Class::Ghost)));
    }
    let local = standing(check.checker, handed)?;
    let mark = check.checker.scope.mark_of_local(local);
    let type_ = check.checker.rules.local_type(local);
    let before = index.checked_sub(1).map(|before| carried[before]);
    if let Some(cell) = before.filter(|before| before.cell)
        && let Some(cell_of) = crate::places::cells::cell_of(&*cells, cell.origin)
        && let Some(entry) = position
            .checked_sub(1)
            .and_then(|at| check.checker.scope.entries().get(depth + at))
            .map(|entry| Value::from(entry.local))
        && let Some(holding) = luminus_checker_tokens::search::address::access_holding(
            &mut check.asking(),
            type_,
            cell_of.held,
            entry,
        )?
    {
        return Ok((holding, mark));
    }
    Ok((type_, mark))
}

/// What a loop or a join point carries of the locals around it that its
/// body names and does not write (`handed_locals`): each as a binder and in its
/// result.
pub(crate) fn carried<'s>(
    check: &mut Walking<'s>,
    body: Node,
    written: &[&'s str],
) -> Stopping<Vec<Handed<'s>>> {
    let named = named_in(check, body, written);
    handed_locals(&mut check.tokens(), named, &[], written, Some(&[]))
}

/// The names of the locals around a part that its body reads and does
/// not write, each once, in the order they are read. O(the names of the
/// body).
pub(super) fn named_in<'s>(check: &Walking<'s>, body: Node, written: &[&'s str]) -> Vec<&'s str> {
    let statement = check.checker.here.statement();
    let mut named = Vec::new();
    luminus_names::blocks::walk_from(
        statement,
        body,
        &|name| local_of(&check.checker.scope, name).is_some() && !written.contains(&name),
        &mut |text, _, _| {
            if !named.contains(&text) {
                named.push(text);
            }
            false
        },
    );
    named
}

/// What a join point, a label or a loop is handed of the locals around
/// it, given the names its body reads but those `bound`, and `also`:
/// each value used once it reads, since its body reads no value used
/// once from before it (`luminus_rules`, `join.rs`), and each local of
/// the scope whose type names one handed, read or not, with a name or
/// with none, but a value used once it does not read, which handing
/// would use. Where `tokens` is given, each token of the scope too, but
/// the locals it names: a loop's written variables, which are binders
/// of its own and enter as its written variables, not as what it
/// carries (`language/values.md`, `loop`, Tokens); and but a token that
/// a value used once it reads holds by its value, which enters with that
/// value (`held_by_one_carried`). Its types are written over the
/// binders before it (`Rebinding`), so a local left outside would keep
/// a type over the local outside, which no longer converts with the
/// binder's: a fact of the scope would not be found for the binder. In
/// the order of the scope, so that a type names only binders before it.
/// O(the names read and the dependents of those handed, by
/// `Dependents`).
pub(crate) fn handed_locals<'s>(
    check: &mut luminus_checker_tokens::view::Tokens<'_, 's>,
    read: Vec<&'s str>,
    also: &[Handed<'s>],
    bound: &[&'s str],
    tokens: Option<&[luminus_rules::Local]>,
) -> Stopping<Vec<Handed<'s>>> {
    let mut read_locals = Vec::new();
    let mut handed: Vec<(usize, Handed<'s>, luminus_rules::Local)> = Vec::new();
    for &also in also {
        if let Some((position, local)) = check.checker.scope.standing_for(also.origin) {
            read_locals.push(local);
            handed.push((position, also, local));
        }
    }
    // Each token of the scope, where asked: the search may take it
    // inside, where no name reads it.
    let live = match tokens {
        Some(_) => luminus_checker_asking::unify::live_tokens(&mut check.asking())?,
        None => Vec::new(),
    };
    let written = tokens.unwrap_or_default();
    // The values used once the body reads, which it carries whole.
    let mut carried_whole = Vec::new();
    if !live.is_empty() {
        for &name in &read {
            if let Some((local, _)) = local_of(&check.checker.scope, name)
                && !bound.contains(&name)
                && used_once(&mut check.tokens(), local)?
            {
                carried_whole.push(local);
            }
        }
    }
    for (position, local) in live {
        if handed.iter().any(|&(_, _, at)| at == local)
            || written.contains(&local)
            || held_by_one_carried(check, local, &carried_whole)?
        {
            continue;
        }
        let name = check.checker.scope.entries()[position].name.filter(|name| {
            check.checker.scope.find_depth(name) == Some(position) && !bound.contains(name)
        });
        let origin = check.checker.scope.origin_of(local);
        read_locals.push(local);
        let (token, cell) = (true, false);
        handed.push((
            position,
            Handed {
                origin,
                name,
                token,
                cell,
            },
            local,
        ));
    }
    for name in read {
        if bound.contains(&name) {
            continue;
        }
        let Some((local, position)) = local_of(&check.checker.scope, name) else {
            continue;
        };
        read_locals.push(local);
        if used_once(&mut check.tokens(), local)? && !handed.iter().any(|&(_, _, at)| at == local) {
            let origin = check.checker.scope.origin_of(local);
            let (name, token, cell) = (Some(name), false, false);
            handed.push((
                position,
                Handed {
                    origin,
                    name,
                    token,
                    cell,
                },
                local,
            ));
        }
    }
    // The dependents of each handed, and theirs.
    let mut next = 0;
    while let Some(&(_, _, of)) = handed.get(next) {
        next += 1;
        for (position, dependent) in luminus_checker_state::dependents::dependents_of(
            check.checker,
            of,
            (
                luminus_checker_state::dependents::Through::Type,
                luminus_checker_state::dependents::Named::AsItStands,
            ),
        )? {
            if handed.iter().any(|&(_, _, local)| local == dependent)
                || (!read_locals.contains(&dependent) && used_once(&mut check.tokens(), dependent)?)
            {
                continue;
            }
            let name = check.checker.scope.entries()[position]
                .name
                .filter(|name| check.checker.scope.find_depth(name) == Some(position));
            if name.is_some_and(|name| bound.contains(&name)) {
                continue;
            }
            let (origin, token, cell) = (check.checker.scope.origin_of(dependent), false, false);
            handed.push((
                position,
                Handed {
                    origin,
                    name,
                    token,
                    cell,
                },
                dependent,
            ));
        }
    }
    handed.sort_by_key(|&(position, _, _)| position);
    Ok(handed.into_iter().map(|(_, handed, _)| handed).collect())
}

/// Whether a token is a path of a value the body carries whole: one whose
/// value, not its type, names it. The value enters with its paths
/// (`language/memory.md`, Records: "`v` alone uses every field"), so
/// the token is not handed beside it. O(the dependents of the token).
fn held_by_one_carried(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    token: luminus_rules::Local,
    carried: &[luminus_rules::Local],
) -> Stopping<bool> {
    use luminus_checker_state::dependents::{Named, Through, dependents_of};
    if carried.is_empty() {
        return Ok(false);
    }
    let by_type = dependents_of(check.checker, token, (Through::Type, Named::AsItStands))?;
    Ok(dependents_of(
        check.checker,
        token,
        (Through::TypeOrValue, Named::AsItStands),
    )?
    .iter()
    .any(|&(_, local)| {
        carried.contains(&local) && !by_type.iter().any(|&(_, typed)| typed == local)
    }))
}

/// What a label whose body is the rest of the block of a statement is
/// given of the locals that rest reads, but the names `bound` the
/// statement binds (`handed_locals`). O(the places of the names of the
/// statement), beside the places read once.
pub(crate) fn used_once_in_rest<'s>(
    check: &mut Walking<'s>,
    node: Node,
    bound: &[&'s str],
) -> Stopping<Vec<Handed<'s>>> {
    let statement = check.checker.here.statement();
    let (places, parents) = check.statement_walk.name_places(|| places_of(statement));
    let mut at = node;
    let block = loop {
        match parents[at.index()] {
            Some(parent) if statement.kind(parent) == NodeKind::Block => break Some(parent),
            Some(parent) => at = parent,
            None => break None,
        }
    };
    let Some(block) = block else {
        return Ok(Vec::new());
    };
    let end = |node: Node| crate::writes::end(statement, node);
    let (from, to) = (end(node), end(block));
    let mut read: Vec<&'s str> = places
        .iter()
        .filter(|(_, places)| {
            let first = places.partition_point(|&place| place < from);
            places.get(first).is_some_and(|&place| place < to)
        })
        .map(|(name, _)| *name)
        .collect();
    read.sort_unstable();
    handed_locals(&mut check.tokens(), read, &[], bound, None)
}
