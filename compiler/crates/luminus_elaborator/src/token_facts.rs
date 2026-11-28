//! What the checker knows of the tokens it holds (`language/tokens.md`,
//! What the checker knows of the tokens it holds): the five facts of
//! `memory.lus`, each a look at tokens in scope (`luminus_kernel`,
//! `looks.rs`), stated where a decider reads what the fact speaks of.
//!
//! **Where each is stated.** No fact is bound into the scope. A decider
//! asks for the facts of the terms its reading meets, as an SMT solver
//! instantiates a lemma only where a term matches its trigger, and as
//! `omega` adds the facts of the atoms it meets:
//!
//! - the arithmetic (`decided.rs`): of an atom of a fraction that is the
//!   part of an access in scope, `bounded`, and `below_frozen` with each
//!   `Frozen` at its address; of an atom that is the number of an address
//!   an access is at, `placed` (`of_atoms`);
//! - the closure (`equality.rs`): of two sides of an equation at a
//!   `Pointer` type, each the address of an access, `apart`; of two
//!   accesses at one address, one of whose contents, or the value it
//!   holds, is a side, `agree` (`of_addresses`).
//!
//! A token is one a look may take (`Check::looked_in_hand`). A fact of two
//! tokens is stated where neither was used before the statement in work
//! began, so they were in hand together there, which the kernel's rule
//! asks in its own terms. A premise, `sized` and `above`, is stated only
//! where it computes to a type of one value: a fact whose premise is not
//! known is not stated.
//!
//! Time: O(the atoms, each with the accesses of one address, and the
//! accesses in scope once where an atom is a fraction); for the closure,
//! the pairs of sides at a `Pointer` type with the accesses at each.
//! Space: the facts made.

use luminus_kernel::{Callee, Reading, StandsFor, Value};

use crate::elaboration::{Elab, Elaborator};
use crate::roles::Role;
use crate::unify::Token;

/// A fact: its proof and its type.
type Fact = (Value, Value);

/// The facts of the atoms a reading of arithmetic read (the top of the
/// module).
pub(crate) fn of_atoms(check: &mut Elaborator<'_>, reading: &Reading) -> Elab<Vec<Fact>> {
    let mut parts = Vec::new();
    let mut addresses = Vec::new();
    for stands in &reading.unknowns {
        match *stands {
            StandsFor::Fraction(atom) => parts.push(atom),
            StandsFor::Natural(atom) | StandsFor::Above(atom) => {
                if let Some(at) = numbered(check, atom)? {
                    addresses.push(at);
                }
            }
            _ => {}
        }
    }
    let mut made = Vec::new();
    if !parts.is_empty() {
        for token in accesses(check)? {
            let Some([type_, at, content, part]) = check.access_parts(token.type_)? else {
                continue;
            };
            let mut read = false;
            for &atom in &parts {
                if check.converts_as_it_stands(part, atom)? {
                    read = true;
                    break;
                }
            }
            if !read {
                continue;
            }
            let Some(access) = held(check, &token)? else {
                continue;
            };
            made.extend(fact_of(
                check,
                Role::TokenBounded,
                &[type_, at, content, part],
                1,
                &[access],
                &[1],
            )?);
            for (frozen, frozen_type) in frozen_at(check, at)? {
                let Some(arguments) =
                    crate::roles::library_call(check, frozen_type, &[Role::Frozen])?
                else {
                    continue;
                };
                let [_, _, held_content] = arguments[..] else {
                    continue;
                };
                made.extend(fact_of(
                    check,
                    Role::BelowFrozen,
                    &[type_, at, content, held_content, part],
                    1,
                    &[access, frozen],
                    &[1, 2],
                )?);
            }
        }
    }
    for at in addresses {
        for token in at_address(check, at)? {
            let Some([type_, token_at, content, part]) = check.access_parts(token.type_)? else {
                continue;
            };
            let Some(access) = held(check, &token)? else {
                continue;
            };
            made.extend(fact_of(
                check,
                Role::Placed,
                &[type_, token_at, content, part],
                0,
                &[access],
                &[1, 2, 3],
            )?);
            break;
        }
    }
    Ok(made)
}

/// The facts of the sides the closure reads (the top of the module): of
/// two sides at a `Pointer` type, each the address of an access in scope,
/// that they differ, and of two accesses at one address whose content is
/// read that their contents are one. What the search's index answers is
/// asked last, of the tokens of a pair that may stand.
pub(crate) fn of_addresses(check: &mut Elaborator<'_>, sides: &[Value]) -> Elab<Vec<Fact>> {
    let mut made = Vec::new();
    if sides.is_empty() {
        return Ok(made);
    }
    // The accesses at each side at a `Pointer` type, each side once.
    let mut read: Vec<Value> = Vec::new();
    let mut at_sides: Vec<Vec<(Token, [Value; 4])>> = Vec::new();
    for &side in sides {
        let Some(type_) = check.type_of_waiting(side)? else {
            continue;
        };
        if crate::roles::library_call(check, type_, &[Role::Pointer])?.is_none() {
            continue;
        }
        let mut seen = false;
        for &other in &read {
            if check.converts_as_it_stands(other, side)? {
                seen = true;
                break;
            }
        }
        if seen {
            continue;
        }
        read.push(side);
        let mut there = Vec::new();
        for token in at_address(check, side)? {
            if let Some(parts) = check.access_parts(token.type_)? {
                there.push((token, parts));
            }
        }
        if !there.is_empty() {
            at_sides.push(there);
        }
    }
    // An access at each of two addresses.
    for place in 0..at_sides.len() {
        for other in place + 1..at_sides.len() {
            for (left_token, [type_, a, x, p]) in at_sides[place].clone() {
                for (right_token, [other_type, b, y, q]) in at_sides[other].clone() {
                    if !check.converts_as_it_stands(type_, other_type)? {
                        continue;
                    }
                    let (Some((left, left_hand)), Some((right, right_hand))) = (
                        together(check, &left_token)?,
                        together(check, &right_token)?,
                    ) else {
                        continue;
                    };
                    if !left_hand.with(right_hand) {
                        continue;
                    }
                    made.extend(fact_of(
                        check,
                        Role::TokensApart,
                        &[type_, a, b, x, y, p, q],
                        2,
                        &[left, right],
                        &[2],
                    )?);
                }
            }
        }
    }
    // Two accesses at one address, one of whose contents is read.
    let mut all = Vec::new();
    for token in accesses(check)? {
        if let Some(parts) = check.access_parts(token.type_)? {
            all.push((token, parts));
        }
    }
    for first in 0..all.len() {
        for second in first + 1..all.len() {
            let (left_token, [type_, at, x, p]) = all[first].clone();
            let (right_token, [other_type, other_at, y, q]) = all[second].clone();
            if !check.converts_as_it_stands(at, other_at)?
                || !check.converts_as_it_stands(type_, other_type)?
                || !(content_read(check, x, sides)? || content_read(check, y, sides)?)
            {
                continue;
            }
            let (Some((left, left_hand)), Some((right, right_hand))) = (
                together(check, &left_token)?,
                together(check, &right_token)?,
            ) else {
                continue;
            };
            if !left_hand.with(right_hand) {
                continue;
            }
            made.extend(fact_of(
                check,
                Role::TokensAgree,
                &[type_, at, x, y, p, q],
                1,
                &[left, right],
                &[2],
            )?);
        }
    }
    Ok(made)
}

/// The fields `facts` of a call of the member of `role` on `given`, then
/// a proof of each of the `premises` binders after them, then `tokens`:
/// none where a premise does not compute to a type of one value, or the
/// call is refused.
fn fact_of(
    check: &mut Elaborator<'_>,
    role: Role,
    given: &[Value],
    premises: usize,
    tokens: &[Value],
    facts: &[u32],
) -> Elab<Vec<Fact>> {
    let Some((block, member)) = check.elaboration.role(role) else {
        return Ok(Vec::new());
    };
    let target = check.writer_mut().import(block, member);
    let Ok((_, type_)) = crate::unify::applied(check, Callee::Member(target), &[]) else {
        return Ok(Vec::new());
    };
    let Ok(mut telescope) = check.telescope(type_) else {
        return Ok(Vec::new());
    };
    let mut values = Vec::with_capacity(given.len() + premises + tokens.len());
    for &value in given {
        if crate::unify::give_fitted(check, &mut telescope, value).is_err() {
            return Ok(Vec::new());
        }
        values.push(value);
    }
    for _ in 0..premises {
        let premise = check.parameter(&telescope)?;
        let Ok(Some(proof)) = check.one_value(premise) else {
            return Ok(Vec::new());
        };
        if crate::unify::give_fitted(check, &mut telescope, proof).is_err() {
            return Ok(Vec::new());
        }
        values.push(proof);
    }
    values.extend_from_slice(tokens);
    let Ok((value, _)) = crate::unify::applied(check, Callee::Member(target), &values) else {
        return Ok(Vec::new());
    };
    let mut made = Vec::with_capacity(facts.len());
    for &field in facts {
        let fact = check.field_of(value, field)?;
        let Some(type_) = check.type_of_waiting(fact)? else {
            continue;
        };
        made.push((fact, type_));
    }
    Ok(made)
}

/// Whether a content is read among the sides: it, or the value it holds.
fn content_read(check: &mut Elaborator<'_>, content: Value, sides: &[Value]) -> Elab<bool> {
    let value = crate::heads::content_value(check, content)?.flatten();
    for &side in sides {
        if check.converts_as_it_stands(content, side)?
            || value
                .is_some_and(|value| matches!(check.converts_as_it_stands(value, side), Ok(true)))
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The address an atom is the number of, through its view.
fn numbered(check: &mut Elaborator<'_>, atom: Value) -> Elab<Option<Value>> {
    let weak = check.weak_head(atom)?;
    let Some((_, arguments)) = check.application(weak)? else {
        return Ok(None);
    };
    let Some(&number_of) = arguments.last() else {
        return Ok(None);
    };
    let Some(call) = crate::roles::library_call(check, number_of, &[Role::AddressOf])? else {
        return Ok(None);
    };
    Ok(match call[..] {
        [_, at] => Some(at),
        _ => None,
    })
}

/// The accesses in scope, innermost first.
fn accesses(check: &mut Elaborator<'_>) -> Elab<Vec<Token>> {
    let Some((block, member)) = check.elaboration.role(Role::Access) else {
        return Ok(Vec::new());
    };
    let head = crate::tokens::Head::former(Some(block), member);
    crate::unify::tokens_here(check, &head)
}

/// The tokens in scope at an address, innermost first.
fn at_address(check: &mut Elaborator<'_>, at: Value) -> Elab<Vec<Token>> {
    let Value::Local(root) = crate::addresses::root(check, at)? else {
        return Ok(Vec::new());
    };
    let mut found = Vec::new();
    for token in crate::unify::tokens_at(check, crate::addresses::Root::Local(root))? {
        let Some([_, token_at, _, _]) = check.access_parts(token.type_)? else {
            continue;
        };
        if check.converts_as_it_stands(token_at, at)? {
            found.push(token);
        }
    }
    Ok(found)
}

/// The `Frozen` facts in scope at an address.
fn frozen_at(check: &mut Elaborator<'_>, at: Value) -> Elab<Vec<Fact>> {
    let Some((block, member)) = check.elaboration.role(Role::Frozen) else {
        return Ok(Vec::new());
    };
    let head = (
        std::sync::Arc::as_ptr(block) as usize,
        member.index() as u32,
    );
    let mut found = Vec::new();
    for (fact, type_) in crate::unify::facts_here(check, head)? {
        let Some(arguments) = crate::roles::library_call(check, type_, &[Role::Frozen])? else {
            continue;
        };
        let [_, frozen_at, _] = arguments[..] else {
            continue;
        };
        if check.converts_as_it_stands(frozen_at, at)? {
            found.push((fact, type_));
        }
    }
    Ok(found)
}

/// A token as a value, where a look may take it.
fn held(check: &mut Elaborator<'_>, token: &Token) -> Elab<Option<Value>> {
    let mut value = Value::Local(token.local);
    for &field in &token.path {
        value = check.field_of(value, field)?;
    }
    Ok(match check.looked_in_hand(value) {
        Ok(true) => Some(value),
        Ok(false) | Err(_) => None,
    })
}

/// Where a token a look takes with others is in hand: where the walk
/// stands, and where the statement in work began (it came in before it,
/// and no use before then took it). Two tokens are in hand together where
/// both are at one of the two.
#[derive(Clone, Copy)]
struct InHand {
    now: bool,
    began: bool,
}

impl InHand {
    fn with(self, other: Self) -> bool {
        (self.now && other.now) || (self.began && other.began)
    }
}

/// A token as a value where a look may take it with others, and where it
/// is in hand; none where it is in hand at neither point.
fn together(check: &mut Elaborator<'_>, token: &Token) -> Elab<Option<(Value, InHand)>> {
    let Some(value) = held(check, token)? else {
        return Ok(None);
    };
    let now = crate::tokens::index::spent(check, token.local, &token.path).is_none();
    let began = match crate::front::statement_began(check) {
        Some(depth) => match depth.began_at() {
            Some(before) if depth.before(token.local) => {
                crate::tokens::index::spent_before(check, token.local, &token.path, before)
                    .is_none()
            }
            _ => false,
        },
        None => false,
    };
    Ok((now || began).then_some((value, InHand { now, began })))
}
