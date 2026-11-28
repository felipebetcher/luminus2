//! What the checker knows of the tokens it holds (`language/tokens.md`,
//! What the checker knows of the tokens it holds): the five facts of
//! `memory.lus`, each a look at tokens in scope (`luminus_kernel`,
//! `looks.rs`), stated where a decided procedure reads a term the fact
//! speaks of.
//!
//! **A fact is an instance at a term read.** Each fact speaks of a
//! token through a term its type holds: `placed` and `apart` through its
//! address, `bounded` and `below_frozen` through its part, `agree`
//! through its content. A term a decided procedure reads finds the
//! accesses that hold it by one lookup in the index of the scope
//! (`unify.rs`, `Hypotheses`): at an address through the one reader of
//! what is at an address (`tokens::at_address`), which reads the class of
//! its root and compares by conversion alone (`addresses::same`), so
//! stating a fact asks the arithmetic nothing and no question asks
//! itself; at a part or a content by the head of the term
//! (`accesses_holding`).
//!
//! - The arithmetic (`decided.rs`), at the atoms of its reading
//!   (`of_atoms`), as it states the ranges of views: an atom that is the
//!   part of an access gives `bounded`, and `below_frozen` with each
//!   `Frozen` at its address; one that is the number of an address gives
//!   `placed` of each access at it.
//! - The closure (`equality.rs`), at its nodes, in the rounds the rules
//!   with a condition run (`instances`, beside `conditional.rs`), each
//!   fact tried once by its role and the places of its tokens and given
//!   as an equation or a difference: a node that is the content of an
//!   access, or the value it holds, gives `agree` with each other access at its address; two
//!   accesses whose addresses are nodes of one class give `apart`, a
//!   difference of two sides of one class, so the contradiction where
//!   their parts sum above 1, and `agree` where the two addresses are one.
//!   The kernel's tree of rules does not hold these patterns: a pattern
//!   is a token held, not a term shape, so the index is the scope's.
//!
//! This is E-matching with the scope's index for the patterns (de Moura
//! and Bjørner, CADE 2007): a pattern here is a token held, not a term
//! shape, so the kernel's tree does not hold it. Iris's
//! `pointsto_agree` is applied where two points-to at one location meet,
//! and Viper's Silicon derives the separation of two chunks of one field
//! where a heap access names them; so here a pair is formed only where
//! two addresses are one class.
//!
//! **Which tokens.** A token is one a look may take
//! (`Check::looked_in_hand`), entered in the index once: a local that
//! stands for its origin and has no value. Two tokens are two where
//! neither place holds the other, the relation the kernel's look asks
//! (`replay/uses.rs`, `within`). A fact of two tokens is stated where
//! they were in hand together: no use of either came before the later of
//! their bindings, the kernel's rule read off the search's index of the
//! log (`tokens/index.rs`, `bound_at`, `spent_before`). A premise, `sized` and `above`, is stated
//! only where it computes to a type of one value.
//!
//! **In a loop.** A fact only proves more, so it reads as it stands
//! (`shapes::Stands`) and keeps no part of a loop's head: a step that
//! cannot wait would keep it, and a part kept for a fact tried would
//! refuse a call that changes it. A token carried with parts is kept in
//! the index under a key every lookup reads (`Term::Waiting`,
//! `addresses::Root::Waiting`); where a part of an access found is a part
//! not decided yet (`settled`), no fact is stated of it, and a goal the
//! decided procedure does not prove waits on that part (`Facts::rests_on`),
//! asked again once the head is decided, when the fact reads its value.
//!
//! Time: for each node read, one lookup and the accesses under its key
//! (at an address, those of the class of its root), each compared by
//! conversion, and those carried with parts not decided, a weak head
//! each; the pairs only within one class. A hole that reads no term of a
//! token pays a lookup per node, whatever the tokens in scope. Space: the
//! accesses found at nodes, and the facts tried.

use luminus_decide::closure::Node;
use luminus_kernel::{Callee, Value};
use luminus_structures::Set;
use luminus_terms::Unknown;

use crate::elaboration::{Elab, Elaborator};
use crate::equality::Reader;
use crate::roles::Role;
use crate::tokens::Held;
use crate::unify::Spoken;

/// A fact: its proof and its type.
type Fact = (Value, Value);

/// A token's place: its local and the fields read of it.
type Place = (luminus_kernel::Local, Vec<u32>);

/// An access found at a node: the token and its type's parts, the type
/// of its cell, its address, its content and its part.
#[derive(Clone)]
struct Found {
    token: Held,
    parts: [Value; 4],
}

/// What the facts of one search found and tried, across its rounds.
#[derive(Default)]
pub(crate) struct Facts {
    /// The node of the statement the goal stands in, where a reading of
    /// an address that runs out of its budget is said; none for a goal
    /// at a token, where no fact at an address is stated.
    node: Option<luminus_syntax::Node>,
    /// How many nodes of the reader were read.
    read: usize,
    /// The accesses at the nodes of a `Pointer` type, each with its node.
    at_nodes: Vec<(Node, Found)>,
    /// Each fact tried: its role and the places of its tokens.
    tried: Set<(Role, Vec<Place>)>,
    /// The first part of a loop's head not decided yet that an access
    /// found holds: no fact is stated of that access, and a goal not
    /// proved without it waits on the part (`rests_on`).
    rests_on: Option<Unknown>,
}

impl Facts {
    /// The facts of a goal that stands at `at`.
    pub(crate) fn at(at: crate::names::At) -> Self {
        Self {
            node: match at {
                crate::names::At::Node(node) => Some(node),
                crate::names::At::Token(_) => None,
            },
            ..Self::default()
        }
    }

    /// How many facts were tried: each counts as a merge of the closure
    /// it is given to (`equality.rs`).
    pub(crate) fn tried(&self) -> usize {
        self.tried.len()
    }

    /// The part of a loop's head not decided yet that an access found
    /// holds, where one did: a "no" of the goal is no answer yet, and the
    /// goal waits on it, so it is asked again once the head is decided.
    pub(crate) fn rests_on(&self) -> Option<Unknown> {
        self.rests_on
    }
}

/// Whether two values convert as they stand, a part of a loop's head not
/// decided yet counted as differing: a fact only proves more, so a "no"
/// keeps no part, and an access whose part waits is found by `settled`.
fn converts(check: &mut Elaborator<'_>, one: Value, other: Value) -> Elab<bool> {
    check.converts_with_parts_open(one, other)
}

/// Whether none of the parts of an access found waits on a part of a
/// loop's head not decided yet; else the first that does is what the
/// facts rest on. O(the four parts), a weak head each.
fn settled(check: &mut Elaborator<'_>, facts: &mut Facts, parts: &[Value]) -> Elab<bool> {
    for &part in parts {
        if let Some(unknown) = crate::heads::waiting_on_part(check, part)? {
            facts.rests_on.get_or_insert(unknown);
            return Ok(false);
        }
    }
    Ok(true)
}

/// One round of the facts over the nodes the closure read: `agree` at
/// each content read since the last round, and `apart` and `agree` of the
/// pairs of accesses whose addresses are one class. Each fact new is given to the closure.
/// Whether one was given.
pub(crate) fn instances(
    check: &mut Elaborator<'_>,
    reader: &mut Reader,
    facts: &mut Facts,
) -> Elab<bool> {
    let mut new = Vec::new();
    while facts.read < reader.len() {
        let node = Node(facts.read as u32);
        facts.read += 1;
        let (value, type_) = reader.read_at(node);
        if crate::roles::library_call(
            check,
            crate::shapes::Stands::AsItStands,
            type_,
            &[Role::Pointer],
        )?
        .is_some()
        {
            for found in at_address(check, facts, value)? {
                facts.at_nodes.push((node, found));
            }
            continue;
        }
        new.extend(of_term(check, facts, value, Spoken::Content)?);
    }
    // Two accesses whose addresses are one class.
    let at_nodes = facts.at_nodes.clone();
    for first in 0..at_nodes.len() {
        for second in first + 1..at_nodes.len() {
            let ((left_node, left), (right_node, right)) = (&at_nodes[first], &at_nodes[second]);
            if !reader.same_class(*left_node, *right_node) {
                continue;
            }
            new.extend(apart(check, facts, left, right)?);
            if converts(check, left.parts[1], right.parts[1])? {
                new.extend(agree(check, facts, left, right)?);
            }
        }
    }
    let given = !new.is_empty();
    for (proof, type_) in new {
        crate::equality::given(check, reader, proof, type_)?;
    }
    Ok(given)
}

/// Whether a fact of one token is new: its key not tried, and the token
/// one a look may take.
fn one_token(
    check: &mut Elaborator<'_>,
    facts: &mut Facts,
    role: Role,
    found: &Found,
) -> Elab<bool> {
    let place = (found.token.local, found.token.path.clone());
    if !facts.tried.insert((role, vec![place])) {
        return Ok(false);
    }
    Ok(held(check, &found.token)?.is_some())
}

/// `placed` of an access.
fn placed(check: &mut Elaborator<'_>, found: &Found) -> Elab<Vec<Fact>> {
    let Some(access) = held(check, &found.token)? else {
        return Ok(Vec::new());
    };
    fact_of(check, Role::Placed, &found.parts, 0, &[access], &[1, 2, 3])
}

/// `bounded` of an access, and `below_frozen` with each `Frozen` at its
/// address.
fn bounded(check: &mut Elaborator<'_>, found: &Found) -> Elab<Vec<Fact>> {
    let Some(access) = held(check, &found.token)? else {
        return Ok(Vec::new());
    };
    let [type_, at, content, part] = found.parts;
    let mut made = fact_of(check, Role::TokenBounded, &found.parts, 1, &[access], &[1])?;
    for (frozen, frozen_type) in frozen_at(check, at)? {
        let Some(arguments) = crate::roles::library_call(
            check,
            crate::shapes::Stands::AsItStands,
            frozen_type,
            &[Role::Frozen],
        )?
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
    Ok(made)
}

/// `apart` of two accesses of one type of cell, where they are two
/// tokens held together.
fn apart(
    check: &mut Elaborator<'_>,
    facts: &mut Facts,
    left: &Found,
    right: &Found,
) -> Elab<Vec<Fact>> {
    let ([type_, a, x, p], [other_type, b, y, q]) = (left.parts, right.parts);
    if !converts(check, type_, other_type)? {
        return Ok(Vec::new());
    }
    let Some([left_access, right_access]) = two(check, facts, Role::TokensApart, left, right)?
    else {
        return Ok(Vec::new());
    };
    fact_of(
        check,
        Role::TokensApart,
        &[type_, a, b, x, y, p, q],
        2,
        &[left_access, right_access],
        &[2],
    )
}

/// `agree` of two accesses at one address, where they are two tokens
/// held together.
fn agree(
    check: &mut Elaborator<'_>,
    facts: &mut Facts,
    left: &Found,
    right: &Found,
) -> Elab<Vec<Fact>> {
    let ([type_, at, x, p], [other_type, _, y, q]) = (left.parts, right.parts);
    if !converts(check, type_, other_type)? {
        return Ok(Vec::new());
    }
    let Some([left_access, right_access]) = two(check, facts, Role::TokensAgree, left, right)?
    else {
        return Ok(Vec::new());
    };
    fact_of(
        check,
        Role::TokensAgree,
        &[type_, at, x, y, p, q],
        1,
        &[left_access, right_access],
        &[2],
    )
}

/// The two tokens of a fact of two, as values a look takes: none where
/// the fact was tried, where one place holds the other, or where they are
/// not in hand together.
fn two(
    check: &mut Elaborator<'_>,
    facts: &mut Facts,
    role: Role,
    left: &Found,
    right: &Found,
) -> Elab<Option<[Value; 2]>> {
    let mut places = [
        (left.token.local, left.token.path.clone()),
        (right.token.local, right.token.path.clone()),
    ];
    places.sort();
    let [first, second] = &places;
    if first.0 == second.0 && (first.1.starts_with(&second.1) || second.1.starts_with(&first.1)) {
        return Ok(None);
    }
    if !facts.tried.insert((role, places.to_vec())) {
        return Ok(None);
    }
    let (Some(left_access), Some(right_access)) =
        (held(check, &left.token)?, held(check, &right.token)?)
    else {
        return Ok(None);
    };
    Ok(together(check, &left.token, &right.token).then_some([left_access, right_access]))
}

/// The facts of the atoms a reading of the arithmetic read: of an atom
/// that is the part of an access, `bounded` and `below_frozen`; of one
/// that is the number of an address, `placed` of an access at it. Each
/// tried once across the readings of one goal (`facts`).
pub(crate) fn of_atoms(
    check: &mut Elaborator<'_>,
    reading: &luminus_kernel::Reading,
    facts: &mut Facts,
) -> Elab<Vec<Fact>> {
    let mut made = Vec::new();
    for stands in &reading.unknowns {
        match *stands {
            luminus_kernel::StandsFor::Fraction(atom) => {
                made.extend(of_term(check, facts, atom, Spoken::Part)?);
            }
            luminus_kernel::StandsFor::Natural(atom) | luminus_kernel::StandsFor::Above(atom) => {
                let Some(at) = numbered(check, atom)? else {
                    continue;
                };
                for found in at_address(check, facts, at)? {
                    if one_token(check, facts, Role::Placed, &found)? {
                        made.extend(placed(check, &found)?);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(made)
}

/// The facts of the accesses whose part or content, as `wanted` says, is
/// a term: of a part, `bounded` and `below_frozen`; of a content, `agree`
/// with each other access at its address.
fn of_term(
    check: &mut Elaborator<'_>,
    facts: &mut Facts,
    value: Value,
    wanted: Spoken,
) -> Elab<Vec<Fact>> {
    let mut made = Vec::new();
    for (token, spoken) in crate::unify::accesses_holding(check, value)? {
        if spoken != wanted {
            continue;
        }
        let Some(parts) = check.access_parts(token.type_)? else {
            continue;
        };
        if !settled(check, facts, &parts)? {
            continue;
        }
        let [_, at, content, part] = parts;
        let term = match spoken {
            Spoken::Part => part,
            Spoken::Content => crate::heads::content_value(
                check,
                crate::shapes::Stands::WhereTheStepStands,
                content,
            )?
            .flatten()
            .unwrap_or(content),
        };
        if !converts(check, term, value)? {
            continue;
        }
        let token = Held {
            local: token.local,
            path: token.path,
            type_: token.type_,
        };
        let found = Found { token, parts };
        match spoken {
            Spoken::Part => {
                if one_token(check, facts, Role::TokenBounded, &found)? {
                    made.extend(bounded(check, &found)?);
                }
            }
            Spoken::Content => {
                for other in at_address(check, facts, at)? {
                    made.extend(agree(check, facts, &found, &other)?);
                }
            }
        }
    }
    Ok(made)
}

/// The accesses in scope at an address, live and spent, through the one
/// reader of what is at an address, as it stands
/// (`tokens::at_address`, `Reach::AtAsItStands`), which asks the
/// arithmetic nothing; none for a goal at a token, where no fact at an
/// address is stated. An address, or the address of an access, that is a
/// part of a loop's head not decided yet is what the facts rest on.
fn at_address(check: &mut Elaborator<'_>, facts: &mut Facts, at: Value) -> Elab<Vec<Found>> {
    let Some(node) = facts.node else {
        return Ok(Vec::new());
    };
    if !settled(check, facts, &[at])? {
        return Ok(Vec::new());
    }
    let placed = crate::tokens::at_address(check, node, at, crate::tokens::Reach::AtAsItStands)?;
    if let Some(part) = placed.rests_on {
        facts.rests_on.get_or_insert(part);
    }
    let mut found = Vec::new();
    for token in placed.live.into_iter().chain(placed.spent) {
        if let Some(parts) = check.access_parts(token.type_)?
            && settled(check, facts, &parts)?
        {
            found.push(Found { token, parts });
        }
    }
    Ok(found)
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

/// The address an atom is the number of, through its view.
fn numbered(check: &mut Elaborator<'_>, atom: Value) -> Elab<Option<Value>> {
    let weak = check.weak_head(atom)?;
    let Some((_, arguments)) = check.application(weak)? else {
        return Ok(None);
    };
    let Some(&number_of) = arguments.last() else {
        return Ok(None);
    };
    let Some(call) = crate::roles::library_call(
        check,
        crate::shapes::Stands::AsItStands,
        number_of,
        &[Role::AddressOf],
    )?
    else {
        return Ok(None);
    };
    Ok(match call[..] {
        [_, at] => Some(at),
        _ => None,
    })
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
        let Some(arguments) = crate::roles::library_call(
            check,
            crate::shapes::Stands::AsItStands,
            type_,
            &[Role::Frozen],
        )?
        else {
            continue;
        };
        let [_, frozen_at, _] = arguments[..] else {
            continue;
        };
        if converts(check, frozen_at, at)? {
            found.push((fact, type_));
        }
    }
    Ok(found)
}

/// A token as a value, where a look may take it: the local that stands
/// for its origin, with no value, and no field of a record opened into
/// names (`unify::read_through_names`), so that one token is one entry.
fn held(check: &mut Elaborator<'_>, token: &Held) -> Elab<Option<Value>> {
    let origin = check.elaboration.origin_of(token.local);
    let innermost = check
        .elaboration
        .standing_for(origin)
        .is_none_or(|(_, standing)| standing == token.local);
    if !innermost
        || check.local_value(token.local).is_some()
        || crate::unify::read_through_names(check, token.local, &token.path)
    {
        return Ok(None);
    }
    let mut value = Value::Local(token.local);
    for &field in &token.path {
        value = check.field_of(value, field)?;
    }
    Ok(match check.looked_in_hand(value) {
        Ok(true) => Some(value),
        Ok(false) | Err(_) => None,
    })
}

/// Whether two tokens are in hand together, as the kernel's look asks
/// (`replay/uses.rs`, `looked`): no use of either before the later of
/// their bindings. O(the uses of each).
fn together(check: &mut Elaborator<'_>, left: &Held, right: &Held) -> bool {
    let point = [left.local, right.local]
        .into_iter()
        .map(|local| crate::tokens::index::bound_at(check, local).unwrap_or(0))
        .max()
        .unwrap_or(0);
    [left, right].into_iter().all(|token| {
        crate::tokens::index::spent_before(check, token.local, &token.path, point).is_none()
    })
}
