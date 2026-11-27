//! The moves the search writes: each a call of a `tracked function` of
//! `memory.lus`, bound in front of the statement, and what a request
//! takes of a token by part and by content.
//!
//! Time: a move is one call of a member of `memory.lus`, bound in front
//! of the statement; a part taken asks two decided goals at most, a
//! content one; the arithmetic of two closed parts is O(the words of
//! their numbers). Space: the arguments of the call.

use super::*;

/// Two pieces at one address joined into one by `join_part`.
pub(super) fn joined(
    check: &mut Elaborator<'_>,
    node: Node,
    address: Value,
    left: Held,
    right: Held,
) -> Elab<Held> {
    let at = value_operand(check, node, address)?;
    let left = token_operand(check, node, &left)?;
    let right = token_operand(check, node, &right)?;
    let made = moved(
        check,
        node,
        Role::JoinPart,
        vec![("at", at), ("left", left), ("right", right)],
        1,
    )?;
    held_local(check, made[0])
}

/// The part asked taken of a token (`language/tokens.md`, What a request
/// takes): the token where it holds that part; where decided equality
/// proves the two the same, the token cast to the part asked; where
/// decided arithmetic proves the part asked `q` below the part held `p`,
/// `q` split off it by
/// `split_part`, the rest `part_rest(p, q, below)` staying in scope,
/// which conversion reads as `p` less `q`, so the split takes the token
/// as it is; LUS4019 otherwise. VeriFast leaves the term `g - t` the same
/// way, guarded by `0 < t < g` (`assertions.ml`, `match_coef`). Two
/// decided goals at most.
pub(super) fn part_taken(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    address: Value,
    held: Held,
    position: usize,
    moves: bool,
) -> Elab<Held> {
    let wanted = asked.arguments[position];
    let has = argument_of(check, held.type_, position)?;
    if is_open(check, wanted)? || check.converts_as_it_stands(wanted, has)? {
        return Ok(held);
    }
    // Equal first: a branch that contradicts proves both, and leaves
    // nothing, as the paths around it do.
    match same_argument(check, node, asked.types[position], has, wanted, false)? {
        Same::Converts => return Ok(held),
        Same::Proved(_) if moves => return cast_to(check, node, held, asked, &[position]),
        Same::Proved(_) => return Err(no_room(check, node)),
        Same::Stopped(spent) => return Err(budget(check, node, spent)),
        Same::Apart | Same::Doubt(_) => {}
    }
    let below = check.aside(|check| {
        let Some(goal) = memory_value(check, Role::PartLess, &[wanted, has])? else {
            return Ok::<_, Stop>(None);
        };
        Ok(match prove(check, node, goal)? {
            Proved::Yes(proof) => Some(proof),
            Proved::Stopped(spent) => return Err(budget(check, node, spent)),
            // The part held may be more than the part asked once what
            // it read is solved: no part is short, and the search,
            // which cannot wait, stops with what it waited on.
            Proved::Waits(on) => {
                return Err(crate::unify::waits_not_yet(check, on, at_node(node)));
            }
            Proved::No(_) => None,
        })
    })?;
    let Some(below) = below else {
        return Err(part_short(check, node, asked, address, &held, position));
    };
    if !moves {
        return Err(no_room(check, node));
    }
    let Some(rest) = memory_value(check, Role::PartRest, &[has, wanted, below])? else {
        return Err(part_short(check, node, asked, address, &held, position));
    };
    // Of two closed parts the rest is written as the closed part it
    // computes to, which converts with it.
    let rest = match closed_rest(check, node, has, wanted)? {
        Some(closed) => closed,
        None => rest,
    };
    let at = value_operand(check, node, address)?;
    let p = value_operand(check, node, wanted)?;
    let q = value_operand(check, node, rest)?;
    let access = token_operand(check, node, &held)?;
    let made = moved(
        check,
        node,
        Role::SplitPart,
        vec![("at", at), ("p", p), ("q", q), ("access", access)],
        2,
    )?;
    held_local(check, made[0])
}

/// `a / b` less `c / d`, where both are closed: `(a d - c b) / (b d)`.
fn closed_rest(
    check: &mut Elaborator<'_>,
    node: Node,
    has: Value,
    wanted: Value,
) -> Elab<Option<Value>> {
    let (Some((a, b)), Some((c, d))) = (closed_part(check, has)?, closed_part(check, wanted)?)
    else {
        return Ok(None);
    };
    use luminus_structures::natural::{difference, product};
    let Some(top) = difference(&product(&a, &d), &product(&c, &b)) else {
        return Ok(None);
    };
    if top.is_empty() {
        return Ok(None);
    }
    let bottom = product(&b, &d);
    let (Some(top), Some(bottom)) = (natural(check, node, &top)?, natural(check, node, &bottom)?)
    else {
        return Ok(None);
    };
    memory_value(check, Role::PartFraction, &[top, bottom])
}

/// The top and the bottom of a closed part, in lowest terms.
pub(super) fn closed_part(
    check: &mut Elaborator<'_>,
    part: Value,
) -> Elab<Option<(Vec<u32>, Vec<u32>)>> {
    let (Some(top), Some(bottom)) = (
        memory_value(check, Role::PartTop, &[part])?,
        memory_value(check, Role::PartBottom, &[part])?,
    ) else {
        return Ok(None);
    };
    let top = check.weak_head(top)?;
    let bottom = check.weak_head(bottom)?;
    match (check.closed_natural(top)?, check.closed_natural(bottom)?) {
        (Some(top), Some(bottom)) => Ok(Some((top, bottom))),
        _ => Ok(None),
    }
}

/// A closed `Natural` as a value.
pub(super) fn natural(
    check: &mut Elaborator<'_>,
    node: Node,
    words: &[u32],
) -> Elab<Option<Value>> {
    let Some(of) = crate::contents::library_value(check, Role::Natural, &[])? else {
        return Ok(None);
    };
    let _ = node;
    let typed = check.written_typed(of)?;
    let expected = check.as_expected(&typed)?;
    let typed = check.number(Fresh::NEW, expected, false, words)?;
    Ok(Some(check.value(&typed)?))
}

/// A member of the module of memory at its arguments, as a value.
pub(crate) fn memory_value(
    check: &mut Elaborator<'_>,
    name: Role,
    arguments: &[Value],
) -> Elab<Option<Value>> {
    let Some((block, member)) = check.elaboration.role(name) else {
        return Ok(None);
    };
    let target = check.writer_mut().import(block, member);
    Ok(Some(
        crate::unify::applied(check, luminus_kernel::Callee::Member(target), arguments)?.0,
    ))
}

/// The arguments of a value that is a call of a member of the module of
/// memory, read as written; none for any other value.
pub(super) fn memory_call(
    check: &mut Elaborator<'_>,
    value: Value,
    name: Role,
) -> Elab<Option<Vec<Value>>> {
    let Some((home, named)) = check.elaboration.role(name) else {
        return Ok(None);
    };
    // A call of a member with no body is a rigid value, and of a
    // definition a neutral one.
    let read = check.read_through(value)?;
    let arguments = match read {
        Value::Neutral(neutral) => match crate::equality::called(check, neutral) {
            Some((Some(block), member, arguments))
                if member == named && std::sync::Arc::ptr_eq(home, block) =>
            {
                arguments
            }
            _ => return Ok(None),
        },
        _ => match check.shape(read)? {
            (Shape::Rigid(of, Some(arguments)), _)
                if of.member == named
                    && of
                        .block
                        .is_some_and(|block| std::sync::Arc::ptr_eq(home, block)) =>
            {
                arguments
            }
            _ => return Ok(None),
        },
    };
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    Ok(Some(values))
}

/// The content asked of a token: the token where its content is that one;
/// where `.Uninitialized` is asked of a content of class `free`, the token
/// after `forget`; where a full content is asked of a full one, the token
/// cast to it along the proof that the two are the same, which is
/// LUS3002 where decided equality does not prove it
/// (`language/tokens.md`, The address).
pub(super) fn content_taken(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    address: Value,
    held: Held,
    position: usize,
    (moves, meeting): (bool, bool),
) -> Elab<Held> {
    let wanted = asked.arguments[position];
    let has = argument_of(check, held.type_, position)?;
    if is_open(check, wanted)? || check.converts_as_it_stands(wanted, has)? {
        return Ok(held);
    }
    if is_empty(check, has)? {
        return Ok(held);
    }
    if !is_empty(check, wanted)? {
        // A value the call leaves open inside the content is fixed by
        // the token found, which nothing compares.
        let open = match check.content_value(wanted)? {
            Some(Some(value)) => is_open(check, value)?,
            _ => false,
        };
        if meeting || open {
            return Ok(held);
        }
        return content_proved(check, node, asked, held, position, has, moves);
    }
    let Some(of) = pointed(check, asked)? else {
        return Ok(held);
    };
    // A content used once is not forgotten: it is moved out first.
    let class = check.class_of(of)?;
    if class.in_program != luminus_kernel::Answer::Yes
        || class.used_once != luminus_kernel::Answer::No
    {
        return Err(check.elaboration.error_found_by(
            Code::CellCannotDie,
            "memory.md",
            at_node(node),
            Message::new(
                "an empty cell is asked, and the cell holds a value used once: move it out first",
            ),
        ));
    }
    if !moves {
        return Err(no_room(check, node));
    }
    let at = value_operand(check, node, address)?;
    let access = token_operand(check, node, &held)?;
    let made = moved(
        check,
        node,
        Role::Forget,
        vec![("at", at), ("access", access)],
        1,
    )?;
    held_local(check, made[0])
}

/// A full content asked of a token that holds another: the token cast to
/// it where decided equality proves the two the same, and LUS3002 where
/// it does not.
fn content_proved(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    held: Held,
    position: usize,
    has: Value,
    moves: bool,
) -> Elab<Held> {
    let wanted = asked.arguments[position];
    match same_argument(check, node, asked.types[position], has, wanted, false)? {
        Same::Converts => Ok(held),
        Same::Proved(_) if moves => cast_to(check, node, held, asked, &[position]),
        Same::Proved(_) => Err(no_room(check, node)),
        Same::Stopped(spent) => Err(budget(check, node, spent)),
        Same::Apart | Same::Doubt(_) => Err(content_differs(check, node, wanted, has, &held)),
    }
}

/// Whether a content is `.Uninitialized`.
pub(super) fn is_empty(check: &mut Elaborator<'_>, content: Value) -> Elab<bool> {
    let weak = check.weak_head(content)?;
    let (Shape::Rigid(written, _), _) = check.shape(weak)? else {
        return Ok(false);
    };
    let Some((block, member)) = check.elaboration.role(Role::Content) else {
        return Ok(false);
    };
    let empty = check
        .elaboration
        .constructors(Some(block), member)
        .and_then(|constructors| constructors.first())
        .map(|constructor| constructor.member);
    Ok(Some(written.member) == empty)
}

/// What the address of a request points to: `T` of its `Pointer(T)`.
pub(super) fn pointed(check: &mut Elaborator<'_>, asked: &Asked) -> Elab<Option<Value>> {
    let Some(at) = asked.roles.address else {
        return Ok(None);
    };
    let weak = check.weak_head(asked.types[at])?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    Ok(Some(check.argument_at(arguments, 0)?))
}

/// A token as a part, walked where it is asked: the local and the fields
/// read of it.
pub(crate) fn written(check: &mut Elaborator<'_>, held: &Held) -> Elab<Typed> {
    if let Some(part) = crate::environment::through(check, held.local, &held.path, held.type_)? {
        return Ok(part);
    }
    let subjects: Vec<luminus_kernel::Subject> =
        held.path.iter().map(|_| check.subject()).collect();
    let mut part = check.variable(Fresh::NEW, held.local)?;
    for (&field, subject) in held.path.iter().zip(subjects.into_iter().rev()) {
        part = check.projection(Fresh::NEW, part, &subject, field)?;
    }
    Ok(part)
}

/// A token as the operand of a move.
pub(super) fn token_operand(check: &mut Elaborator<'_>, node: Node, held: &Held) -> Elab<Operand> {
    let part = token_walked(check, held)?;
    Ok(Operand::Walked { node, part })
}

/// A token walked apart, so that its use stands where the statement in
/// front that takes it does, as a move takes its tokens.
pub(crate) fn token_walked(check: &mut Elaborator<'_>, held: &Held) -> Elab<Typed> {
    let held = held.clone();
    check.walked_apart(|check| written(check, &held))
}

/// A value as the operand of a move.
pub(crate) fn value_operand(check: &mut Elaborator<'_>, node: Node, value: Value) -> Elab<Operand> {
    let part = check.walked_apart(|check| Ok::<_, Stop>(check.written_typed(value)?))?;
    Ok(Operand::Walked { node, part })
}

/// A local a move gave, as a token in hand.
pub(crate) fn held_local(check: &mut Elaborator<'_>, local: Local) -> Elab<Held> {
    let type_ = check.local_type(local);
    Ok(Held {
        local,
        path: Vec::new(),
        type_,
    })
}

/// A move: the call of a `tracked function` of the module of memory,
/// bound in front of the statement and opened into `count` names with
/// none written, or the one name where it gives no tuple.
pub(super) fn moved(
    check: &mut Elaborator<'_>,
    node: Node,
    name: Role,
    operands: Vec<(&'static str, Operand)>,
    count: usize,
) -> Elab<Vec<Local>> {
    let function = crate::cells::role(check, node, name)?;
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    let operands: Vec<(Option<&'static str>, Operand)> = operands
        .into_iter()
        .map(|(name, operand)| (Some(name), operand))
        .collect();
    // The move is a statement in front of the one in work: it is walked
    // where that one began, in no position entered since.
    let made = crate::front::write_in_front(check, statement, operands, |check, operands| {
        let function = function.clone_walked(check)?;
        let began = check.began();
        let call = crate::expression::call_written(check, node, function, operands)?;
        crate::front::opened(check, node, &began, call, count)
    })?;
    match made {
        Some(made) => Ok(made),
        None => Err(no_room(check, node)),
    }
}
