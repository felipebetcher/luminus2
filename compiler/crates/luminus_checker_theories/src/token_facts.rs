//! What the checker knows of the tokens it holds (`language/tokens.md`,
//! What the checker knows of the tokens it holds): the five facts of
//! `memory.lus`, each a look at tokens in scope (`luminus_rules`,
//! `looks.rs`), stated where a decided procedure reads a term the fact
//! speaks of.
//!
//! **A fact is an instance at a term read.** Each fact speaks of a
//! token through a term its type holds: `placed` and `apart` through its
//! address, `bounded` and `below_frozen` through its part, `agree`
//! through its content. A term a decided procedure reads finds the
//! accesses that hold it by one lookup in the index of the scope
//! (`luminus_checker_unification`, `unify.rs`, `Hypotheses`): at an address by its root (`tokens_at`),
//! at a part or a content by the head of the term (`accesses_holding`).
//!
//! - The arithmetic (`decided.rs`), at the atoms of its reading
//!   (`of_atoms`), as it states the ranges of views: an atom that is the
//!   part of an access gives `bounded`, and `below_frozen` with each
//!   `Frozen` at its address; one that is the number of an address gives
//!   `placed` of each access at it.
//! - The closure (`equality/`), at its nodes, in the rounds the rules
//!   with a condition run (`instances`, beside `conditional.rs`), each
//!   fact tried once by its role and the places of its tokens and given
//!   as an equation or a difference: a node that is the content of an
//!   access, or the value it holds, gives `agree` with each other access at its address; two
//!   accesses whose addresses are nodes of one class give `apart`, a
//!   difference of two sides of one class, so the contradiction where
//!   their parts sum above 1, and `agree` where the two addresses are one.
//!   The rules' tree of rules does not hold these patterns: a pattern
//!   is a token held, not a term shape, so the index is the scope's.
//!
//! This is E-matching with the scope's index for the patterns (de Moura
//! and Bjørner, CADE 2007): a pattern here is a token held, not a term
//! shape, so the rules' tree does not hold it. Iris's
//! `pointsto_agree` is applied where two points-to at one location meet,
//! and Viper's Silicon derives the separation of two chunks of one field
//! where a heap access names them; so here a pair is formed only where
//! two addresses are one class.
//!
//! **Which tokens.** A token is one a look may take
//! (`Check::looked_in_hand`), entered in the index once: a local that
//! stands for its origin and has no value. Two tokens are two where
//! neither place holds the other, the relation the rules' look asks
//! (`replay/uses.rs`, `within`). A fact of two tokens is stated where
//! they were in hand together: no use of either came before the later of
//! their bindings, the rule read off the search's index of the
//! log (`luminus_checker_state`, `path_index.rs`, `bound_at`, `spent_before`). A premise, `sized` and `above`, is stated
//! only where it computes to a type of one value.
//!
//! Time: for each node read, one lookup and the accesses under its key,
//! each compared by conversion; the pairs only within one class. A
//! hole that reads no term of a token pays a lookup per node, whatever
//! the tokens in scope. Space: the accesses found at nodes, and the
//! facts tried.

use luminus_checker_state::checker::Checker;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_decision_procedures::closure::Node;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::Reads;
use luminus_rules::{Callee, Value};
use luminus_structures::Set;

use crate::equality::Reader;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::{Reading as _, Stopping};
use luminus_checker_unification::token_requests::Held;
use luminus_checker_unification::unify::Spoken;
use luminus_names::role_table::Role;

/// A fact: its proof and its type.
type Fact = (Value, Value);

/// A token's place: its local and the fields read of it.
type Place = (luminus_rules::Local, Vec<u32>);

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
    /// How many nodes of the reader were read.
    read: usize,
    /// The accesses at the nodes of a `Pointer` type, each with its node.
    at_nodes: Vec<(Node, Found)>,
    /// Each fact tried: its role and the places of its tokens.
    // tidy(table): no answer: the facts of one search tried, so each is tried once
    tried: Set<(Role, Vec<Place>)>,
}

impl Facts {
    /// How many facts were tried: each counts as a merge of the closure
    /// it is given to (`equality/`).
    pub(crate) fn tried(&self) -> usize {
        self.tried.len()
    }
}

/// One round of the facts over the nodes the closure read: `agree` at
/// each content read since the last round, and `apart` and `agree` of the
/// pairs of accesses whose addresses are one class. Each fact new is given to the closure.
/// Whether one was given.
pub(crate) fn instances(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    facts: &mut Facts,
) -> Stopping<bool> {
    let mut new = Vec::new();
    while facts.read < reader.len() {
        let node = Node(facts.read as u32);
        facts.read += 1;
        let (value, type_) = reader.read_at(node);
        if luminus_checker_unification::library::library_call(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::AsItStands,
            type_,
            &[Role::Pointer],
        )?
        .is_some()
        {
            for found in at_address(&mut check.asking(), value)? {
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
            if check
                .asking()
                .converts_where_it_stands(left.parts[1], right.parts[1])?
            {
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
    check: &mut Searching<'_, '_>,
    facts: &mut Facts,
    role: Role,
    found: &Found,
) -> Stopping<bool> {
    let place = (found.token.local, found.token.path.clone());
    if !facts.tried.insert((role, vec![place])) {
        return Ok(false);
    }
    Ok(held(check, &found.token)?.is_some())
}

/// `placed` of an access.
fn placed(check: &mut Searching<'_, '_>, found: &Found) -> Stopping<Vec<Fact>> {
    let Some(access) = held(check, &found.token)? else {
        return Ok(Vec::new());
    };
    fact_of(
        &mut check.asking(),
        Role::Placed,
        &found.parts,
        0,
        &[access],
        &[1, 2, 3],
    )
}

/// `bounded` of an access, and `below_frozen` with each `Frozen` at its
/// address.
fn bounded(check: &mut Searching<'_, '_>, found: &Found) -> Stopping<Vec<Fact>> {
    let Some(access) = held(check, &found.token)? else {
        return Ok(Vec::new());
    };
    let [type_, at, content, part] = found.parts;
    let mut made = fact_of(
        &mut check.asking(),
        Role::TokenBounded,
        &found.parts,
        1,
        &[access],
        &[1],
    )?;
    for (frozen, frozen_type) in frozen_at(&mut check.asking(), at)? {
        let Some(arguments) = luminus_checker_unification::library::library_call(
            &mut check.asking(),
            luminus_checker_unification::shapes::Stands::AsItStands,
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
            &mut check.asking(),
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
    check: &mut Searching<'_, '_>,
    facts: &mut Facts,
    left: &Found,
    right: &Found,
) -> Stopping<Vec<Fact>> {
    let ([type_, a, x, p], [other_type, b, y, q]) = (left.parts, right.parts);
    if !check.asking().converts_where_it_stands(type_, other_type)? {
        return Ok(Vec::new());
    }
    let Some([left_access, right_access]) = two(check, facts, Role::TokensApart, left, right)?
    else {
        return Ok(Vec::new());
    };
    fact_of(
        &mut check.asking(),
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
    check: &mut Searching<'_, '_>,
    facts: &mut Facts,
    left: &Found,
    right: &Found,
) -> Stopping<Vec<Fact>> {
    let ([type_, at, x, p], [other_type, _, y, q]) = (left.parts, right.parts);
    if !check.asking().converts_where_it_stands(type_, other_type)? {
        return Ok(Vec::new());
    }
    let Some([left_access, right_access]) = two(check, facts, Role::TokensAgree, left, right)?
    else {
        return Ok(Vec::new());
    };
    fact_of(
        &mut check.asking(),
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
    check: &mut Searching<'_, '_>,
    facts: &mut Facts,
    role: Role,
    left: &Found,
    right: &Found,
) -> Stopping<Option<[Value; 2]>> {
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
    Ok(together(check.checker, &left.token, &right.token)?.then_some([left_access, right_access]))
}

/// The facts of the atoms a reading of the arithmetic read: of an atom
/// that is the part of an access, `bounded` and `below_frozen`; of one
/// that is the number of an address, `placed` of an access at it. Each
/// tried once across the readings of one goal (`facts`).
pub(crate) fn of_atoms(
    check: &mut Searching<'_, '_>,
    unknowns: &[luminus_rules::StandsFor],
    facts: &mut Facts,
) -> Stopping<Vec<Fact>> {
    let mut made = Vec::new();
    for stands in unknowns {
        match *stands {
            luminus_rules::StandsFor::Fraction(atom) => {
                made.extend(of_term(check, facts, atom, Spoken::Part)?);
            }
            luminus_rules::StandsFor::Natural(atom) | luminus_rules::StandsFor::Above(atom) => {
                let Some(at) = numbered(&mut check.asking(), atom)? else {
                    continue;
                };
                for found in at_address(&mut check.asking(), at)? {
                    if one_token(check, facts, Role::Placed, &found)? {
                        made.extend(placed(check, &found)?);
                    }
                }
            }
            luminus_rules::StandsFor::Below(_)
            | luminus_rules::StandsFor::Made
            | luminus_rules::StandsFor::Product(_) => {}
        }
    }
    Ok(made)
}

/// The facts of the accesses whose part or content, as `wanted` says, is
/// a term: of a part, `bounded` and `below_frozen`; of a content, `agree`
/// with each other access at its address.
fn of_term(
    check: &mut Searching<'_, '_>,
    facts: &mut Facts,
    value: Value,
    wanted: Spoken,
) -> Stopping<Vec<Fact>> {
    let mut made = Vec::new();
    for (token, spoken) in
        luminus_checker_unification::unify::accesses_holding(&mut check.asking(), value)?
    {
        if spoken != wanted {
            continue;
        }
        let Some(parts) = check.typing().access_parts(token.type_)? else {
            continue;
        };
        let [_, at, content, part] = parts;
        let term = match spoken {
            Spoken::Part => part,
            Spoken::Content => luminus_checker_unification::heads::content_value(
                &mut check.asking(),
                luminus_checker_unification::shapes::Stands::WhereTheStepStands,
                content,
            )?
            .flatten()
            .unwrap_or(content),
        };
        if !check.asking().converts_where_it_stands(term, value)? {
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
                for other in at_address(&mut check.asking(), at)? {
                    made.extend(agree(check, facts, &found, &other)?);
                }
            }
        }
    }
    Ok(made)
}

/// The accesses in scope at an address: those kept under its root, or
/// under no root since their address starts from a part of a loop's head
/// (`addresses::Root::PartOfAHead`), whose address converts with it as it
/// stands (`luminus_checker_unification`, `unify.rs`, `by_root`). It
/// asks no relation of two addresses (`tokens::at_address`), which reads
/// the arithmetic: through it, three programs of `tests/` broke.
// tidy(as_it_stands): the root an address is kept by, as it stands, as the hypotheses of the scope
// keep it (`luminus_checker_unification`, `addresses.rs`, `key`)
// tidy(decides unify_tokens_at): the accesses a fact of tokens is stated of, at an address as it
// stands: owed to read through `tokens::at_address`
// tidy(decides addresses_root): the key of the accesses a fact of tokens is stated of: owed to read
// through `tokens::at_address`
fn at_address(check: &mut Asking<'_, '_>, at: Value) -> Stopping<Vec<Found>> {
    let Some(root) = luminus_checker_unification::addresses::root(&mut check.checker.rules, at)?
        .as_it_stands()
        .local()
    else {
        return Ok(Vec::new());
    };
    let mut found = Vec::new();
    for token in luminus_checker_unification::unify::tokens_at(
        check,
        &[luminus_checker_unification::addresses::Root::Local(root)],
    )? {
        let Some(parts) = check.typing().access_parts(token.type_)? else {
            continue;
        };
        if check.converts_where_it_stands(parts[1], at)? {
            let token = Held {
                local: token.local,
                path: token.path,
                type_: token.type_,
            };
            found.push(Found { token, parts });
        }
    }
    Ok(found)
}

/// The fields `facts` of a call of the member of `role` on `given`, then
/// a proof of each of the `premises` binders after them, then `tokens`:
/// none where a premise does not compute to a type of one value, or the
/// call is refused.
// tidy(decides type_of_waiting): the type of a fact a look gives, a field of the call it writes
fn fact_of(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    role: Role,
    given: &[Value],
    premises: usize,
    tokens: &[Value],
    facts: &[u32],
) -> Stopping<Vec<Fact>> {
    let Some(look) = check.checker.members.offered(role) else {
        return Ok(Vec::new());
    };
    let target = look.target(check.checker);
    let Some((_, type_)) = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        Callee::Member(target),
        &[],
    )
    .refused_as_none()?
    else {
        return Ok(Vec::new());
    };
    let Some(mut telescope) = check
        .checker
        .rules
        .converting()
        .telescope(type_)
        .refused_as_none()?
    else {
        return Ok(Vec::new());
    };
    let mut values = Vec::with_capacity(given.len() + premises + tokens.len());
    for &value in given {
        if luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            value,
        )
        .refused_as_none()?
        .is_none()
        {
            return Ok(Vec::new());
        }
        values.push(value);
    }
    for _ in 0..premises {
        let premise = check.checker.rules.converting().parameter(&telescope)?;
        let Some(proof) = check
            .checker
            .rules
            .converting()
            .one_value(premise)
            .refused_as_none()?
            .flatten()
        else {
            return Ok(Vec::new());
        };
        if luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            proof,
        )
        .refused_as_none()?
        .is_none()
        {
            return Ok(Vec::new());
        }
        values.push(proof);
    }
    values.extend_from_slice(tokens);
    let Some((value, _)) = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        Callee::Member(target),
        &values,
    )
    .refused_as_none()?
    else {
        return Ok(Vec::new());
    };
    let mut made = Vec::with_capacity(facts.len());
    for &field in facts {
        let fact = check.checker.rules.field_of(value, field)?;
        let Some(type_) = check.checker.rules.converting().type_of_waiting(fact)? else {
            continue;
        };
        made.push((fact, type_));
    }
    Ok(made)
}

/// The address an atom is the number of, through its view.
fn numbered(check: &mut Asking<'_, '_>, atom: Value) -> Stopping<Option<Value>> {
    let weak = check.checker.rules.converting().weak_head(atom)?;
    let Some((_, arguments)) = check.typing().application(weak)? else {
        return Ok(None);
    };
    let Some(&number_of) = arguments.last() else {
        return Ok(None);
    };
    let Some(call) = luminus_checker_unification::library::library_call(
        check,
        luminus_checker_unification::shapes::Stands::AsItStands,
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
fn frozen_at(check: &mut Asking<'_, '_>, at: Value) -> Stopping<Vec<Fact>> {
    let Some(frozen) = check.checker.members.offered(Role::Frozen) else {
        return Ok(Vec::new());
    };
    let (block, member) = frozen.key();
    let head = (block, member.index() as u32);
    let mut found = Vec::new();
    for (fact, type_) in luminus_checker_unification::unify::facts_here(check, head)? {
        let Some(arguments) = luminus_checker_unification::library::library_call(
            check,
            luminus_checker_unification::shapes::Stands::AsItStands,
            type_,
            &[Role::Frozen],
        )?
        else {
            continue;
        };
        let [_, frozen_at, _] = arguments[..] else {
            continue;
        };
        if check.converts_where_it_stands(frozen_at, at)? {
            found.push((fact, type_));
        }
    }
    Ok(found)
}

/// A token as a value, where a look may take it: the local that stands
/// for its origin, with no value, and no field of a record opened into
/// names (`unify::read_through_names`), so that one token is one entry.
fn held(check: &mut Searching<'_, '_>, token: &Held) -> Stopping<Option<Value>> {
    let origin = check.checker.scope.origin_of(token.local);
    let innermost = check
        .checker
        .scope
        .standing_for(origin)
        .is_none_or(|(_, standing)| standing == token.local);
    if !innermost
        || check
            .checker
            .rules
            .converting()
            .local_value(token.local)
            .is_some()
        || luminus_checker_unification::unify::read_through_names(
            check.asking().checker,
            token.local,
            &token.path,
        )
    {
        return Ok(None);
    }
    let mut value = Value::local(token.local);
    for &field in &token.path {
        value = check.checker.rules.field_of(value, field)?;
    }
    Ok((check
        .checker
        .rules
        .counting()
        .looked_in_hand(value)
        .refused_as_none()?
        == Some(true))
    .then_some(value))
}

/// Whether two tokens are in hand together, as the rules' look asks
/// (`replay/uses.rs`, `looked`): no use of either stands before the
/// later of their bindings, in the order the count reads (`path_index.rs`,
/// `Order`). O(the uses of each).
fn together(check: &mut Checker<'_>, left: &Held, right: &Held) -> Stopping<bool> {
    let point = [left.local, right.local]
        .into_iter()
        .map(|local| {
            luminus_checker_state::path_index::bound_at(&mut check.rules, local).unwrap_or((0, 0))
        })
        .max()
        .unwrap_or((0, 0));
    for token in [left, right] {
        if luminus_checker_state::path_index::spent_before(check, token.local, &token.path, point)?
            .is_some()
        {
            return Ok(false);
        }
    }
    Ok(true)
}
