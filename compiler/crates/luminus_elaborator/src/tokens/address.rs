//! A request answered by its address: the candidates at the address, a
//! token above it cut down to it, and a token cast to it along a proof.
//!
//! Time: for a request by its address, O(the tokens of its former in
//! scope) comparisons of two addresses, each a decided goal only where
//! conversion does not answer; a cut down or a cast O(the steps between
//! the two addresses), each a piece read or a proof cast in front. Space:
//! the candidates compared.

use super::*;

/// The answer of a former with an address.
pub(super) fn by_address(
    check: &mut Elaborator<'_>,
    node: Node,
    (type_, asked): (Value, &Asked),
    at: usize,
    asking: Asking<'_>,
) -> Elab<Found> {
    let Asking { moves, meeting, .. } = asking;
    let address = asked.arguments[at];
    if is_open(check, address)? {
        return at_open_address(check, node, asked, at, asking);
    }
    let Compared {
        mut same,
        mut below,
        mut covered,
        overlapping,
        mut doubt,
        spent,
    } = compared(check, node, asked, at, &asking)?;
    // A token that holds some of the cells asked and others is cut at the
    // edges of what is asked, and its piece inside is mended with the
    // others; one whose edges are not decided is in doubt.
    if same.is_empty() && below.is_empty() && moves {
        for held in overlapping {
            match super::sliced::inside(check, node, asked, at, held)? {
                Some(Ok(piece)) => covered.push(piece),
                Some(Err(why)) => {
                    doubt.get_or_insert(why);
                }
                None => {
                    doubt.get_or_insert_with(|| {
                        "a token in scope holds some of the cells asked and not all of them"
                            .to_string()
                    });
                }
            }
        }
    } else if !overlapping.is_empty() {
        doubt.get_or_insert_with(|| {
            "a token in scope holds some of the cells asked and not all of them".to_string()
        });
    }
    // A token above the address asked is cut down to it, one step at a
    // time; pieces below it are mended where their shell is at it, and
    // joined with those at it (`language/tokens.md`, What a request
    // takes: pieces cut from a part are mended into it first).
    if same.is_empty()
        && moves
        && let Some((held, steps)) = below.pop()
    {
        let piece = cut_down(check, node, held, &steps)?;
        // The piece is at the address asked, written as the cut writes
        // it: cast where the two do not convert.
        let theirs = argument_of(check, piece.type_, at)?;
        let piece = match check.converts_as_it_stands(theirs, address)? {
            true => piece,
            false => cast_to(check, node, piece, asked, &[at])?,
        };
        same.push((piece, None, true));
    } else if moves
        && !covered.is_empty()
        && let content = asked_content(check, asked)?
        && let target = crate::addresses::read(check, address)?
        && let Some(mended) =
            super::sliced::mended(check, node, (asked, content), at, &target, covered)?
    {
        // Pieces of an array below the address asked, mended in order of
        // address.
        same.push((mended, None, true));
    } else if moves
        && asked.roles.content.is_some()
        && let content = asked_content(check, asked)?
        && let target = crate::addresses::read(check, address)?
        && let Some(mended) = mended_at(check, node, (content, &asked.head), &target)?
    {
        same.push((mended, None, true));
    } else if moves
        && let Some([of, ..]) = check.access_parts(type_)?
        && let Some(back) = super::reinterpreted::mended(check, node, (asked, at), of)?
    {
        // A cell held at another type is taken back.
        same.push((back, None, true));
    } else if moves
        && asks_access(check, asked)
        && let target = crate::addresses::read(check, address)?
        && let Some(back) = viewed_back(check, node, &target)?
    {
        // A cell of a some-type held at a view of it is taken back.
        same.push((back, None, true));
    } else if moves
        && !asks_access(check, asked)
        && let Some(mended) = super::divided::mended_through(check, node, type_, asked)?
    {
        same.push((mended, None, true));
    }
    // An address that waits on a `match` is answered under each case.
    if same.is_empty() && moves {
        match under_each_case(check, node, type_, asked, at, &asking)? {
            Cased::Token(held) => same.push((held, None, true)),
            Cased::Missing => return Ok(Found::Missing(None)),
            Cased::Not => {}
        }
    }
    if same.is_empty() {
        // A token in doubt answers nothing: where the scope contradicts,
        // the contradiction answers (`find_among`), and every relation of
        // two addresses was proved there.
        if doubt.is_some() && contradicts(check, node)? {
            return Ok(Found::Missing(None));
        }
        if let Some(why) = doubt {
            return Err(in_doubt(check, node, why));
        }
        // A request that takes a part it leaves open reads only: a
        // `Frozen` at the address answers it, thawed.
        if moves
            && let Some(part) = asked.roles.part
            && is_open(check, asked.arguments[part])?
            && let Some(thawed) = thawed(check, node, asked, at, address)?
        {
            return Ok(Found::Token(thawed));
        }
        let went = spent.into_iter().find_map(|(held, place)| {
            let theirs = argument_of(check, held.type_, at).ok()?;
            check
                .converts_as_it_stands(theirs, address)
                .ok()?
                .then_some(place)
                .flatten()
        });
        return Ok(Found::Missing(went));
    }
    // Where some address converts, or is linked to the one asked, those
    // answer: an address proved the same otherwise, by a contradiction in
    // scope, names no piece of it.
    if same.iter().any(|(_, _, kept)| *kept) {
        same.retain(|(_, _, kept)| *kept);
    } else if contradicts(check, node)? {
        // Every address is proved the same by no more than decided
        // equality, which proves any two one where the scope contradicts:
        // the contradiction answers, and no token is taken.
        return Ok(Found::Refuted(Some(same[0].0.type_)));
    }
    if same.len() > 1 && asked.roles.part.is_none() {
        return Err(several(check, node, same.iter().map(|(held, _, _)| held)));
    }
    if !moves && (same.len() > 1 || same[0].1.is_some()) {
        return Err(no_room(check, node));
    }
    // Each piece at the address asked.
    let mut pieces = Vec::with_capacity(same.len());
    for (held, proof, _) in same {
        pieces.push(match proof {
            None => held,
            Some(_) => cast_to(check, node, held, asked, &[at])?,
        });
    }
    let held = match taken(check, node, asked, Some(address), pieces, moves)? {
        Taken::Held(held) => held,
        Taken::Waits { held, on } => return Ok(Found::Deferred { held, on }),
    };
    Ok(Found::Token(match asked.roles.content {
        Some(content) => content_taken(check, node, asked, held, content, (moves, meeting))?,
        None => held,
    }))
}

/// A request whose address is open, wholly or in part, as `Access(last,
/// 0)` with `last` a binder its call leaves out: the address chooses
/// nothing, so it is an open argument as any other, and the request is
/// answered as a former with no address is, by the candidates whose
/// fixed arguments are the same, the address matched as a pattern
/// (`by_arguments`); those must stand at one address, which the answer
/// fixes. At a call, an address that holds an unknown no binder of the
/// call stands for waits for the end of its statement, where a token as
/// it stands answers it (`language/tokens.md`, Where the search runs).
/// O(the tokens of its former in scope) matches.
fn at_open_address(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    at: usize,
    asking: Asking<'_>,
) -> Elab<Found> {
    if asking.moves && !asking.meeting && holds_unknown(check, asked.arguments[at])? {
        return Ok(Found::Waits);
    }
    let (mut live, spent) = candidates(check, asked.key())?;
    live.retain(|held| asking.candidate(held));
    by_arguments(check, node, asked, live, &spent, asking.moves)
}

/// The tokens of a former compared with the address a request asks.
struct Compared {
    /// Those at the address (`AtAddress`).
    same: Vec<AtAddress>,
    /// Those above it, with the steps down to it.
    below: Vec<Above>,
    /// Those below it, pieces of what is asked.
    covered: Vec<Held>,
    /// Those that hold some of the cells asked and others.
    overlapping: Vec<Held>,
    /// What was found where one is neither the same nor apart.
    doubt: Option<String>,
    /// Those a use on the path spent, with where.
    spent: Vec<Spent>,
}

/// The tokens of the class of the address asked compared with it; where
/// none of them is at or above it, every other token of the former,
/// which only decided equality can prove the same. A token that is no
/// candidate of the request is not compared (`Asking::candidate`).
/// O(the tokens of the former).
fn compared(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    at: usize,
    asking: &Asking<'_>,
) -> Elab<Compared> {
    let address = asked.arguments[at];
    let (mut live, mut spent) = at_class(check, asked.key(), address)?;
    live.retain(|held| asking.candidate(held));
    let mut same = Vec::new();
    let mut below = Vec::new();
    let mut covered = Vec::new();
    let mut overlapping = Vec::new();
    let mut doubt = None;
    let mut seen = Vec::with_capacity(live.len());
    for held in live {
        seen.push((held.local, held.path.clone()));
        compare(
            check,
            node,
            asked,
            (at, address),
            held,
            true,
            (&mut same, &mut below, &mut covered, &mut overlapping),
            &mut doubt,
        )?;
    }
    if same.is_empty() && below.is_empty() {
        let (live, others) = candidates(check, asked.key())?;
        for held in live.into_iter().filter(|held| asking.candidate(held)) {
            if seen.contains(&(held.local, held.path.clone())) {
                continue;
            }
            compare(
                check,
                node,
                asked,
                (at, address),
                held,
                false,
                (&mut same, &mut below, &mut covered, &mut overlapping),
                &mut doubt,
            )?;
        }
        spent.extend(others);
    }
    Ok(Compared {
        same,
        below,
        covered,
        overlapping,
        doubt,
        spent,
    })
}

/// The access to an array at the address a request asks mended from the
/// pieces below it, at the content the mend gives where none is asked
/// (`sliced.rs`, `mended`); none where no pieces tile it.
pub(super) fn mended_below(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    at: usize,
) -> Elab<Option<Held>> {
    let Compared {
        mut covered,
        overlapping,
        ..
    } = compared(
        check,
        node,
        asked,
        at,
        &Asking {
            moves: true,
            given: None,
            taken: &[],
            meeting: false,
        },
    )?;
    for held in overlapping {
        match super::sliced::inside(check, node, asked, at, held)? {
            Some(Ok(piece)) => covered.push(piece),
            Some(Err(_)) | None => return Ok(None),
        }
    }
    if covered.is_empty() {
        return Ok(None);
    }
    let target = crate::addresses::read(check, asked.arguments[at])?;
    super::sliced::mended(check, node, (asked, None), at, &target, covered)
}

/// LUS4008: a token in scope at an address neither proved the same as
/// the one asked nor apart from it, with what the arithmetic found.
pub(super) fn in_doubt(check: &mut Elaborator<'_>, node: Node, why: String) -> Stop {
    let message = if why.is_empty() {
        Message::new(
            "a token in scope is at an address neither proved the same as the one asked nor apart from it",
        )
    } else {
        Message::new(
            "a token in scope is at an address neither proved the same as the one asked nor apart from it: {why}",
        )
        .with("why", Named::Text(why))
    };
    check
        .elaboration
        .error(Code::AddressesNeitherSameNorApart, at_node(node), message)
}

/// What a request takes of the pieces that answer it, each at what it
/// asks but its part (`language/tokens.md`, What a request takes): where
/// it fixes its part and exactly one piece holds that part, that piece,
/// and nothing is joined (The search: exactly one candidate answers, or
/// pieces that together cover what is asked); otherwise the pieces joined
/// into one, and the part asked taken of it. A former with no part has
/// one piece. O(the pieces) comparisons of parts and joins.
pub(super) fn taken(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    address: Option<Value>,
    mut pieces: Vec<Held>,
    moves: bool,
) -> Elab<Taken> {
    if pieces.len() > 1
        && let Some(part) = asked.roles.part
        && !is_open(check, asked.arguments[part])?
    {
        let mut holding = Vec::new();
        for (index, held) in pieces.iter().enumerate() {
            let theirs = argument_of(check, held.type_, part)?;
            match same_argument(
                check,
                node,
                asked.types[part],
                theirs,
                asked.arguments[part],
                false,
            )? {
                Same::Converts | Same::Proved(_) => holding.push(index),
                Same::Stopped(spent) => return Err(budget(check, node, spent)),
                Same::Apart | Same::Doubt(_) | Same::Waits(_) => {}
            }
        }
        if let [one] = holding[..] {
            let piece = pieces.swap_remove(one);
            pieces = vec![piece];
        }
    }
    if !moves && pieces.len() > 1 {
        return Err(no_room(check, node));
    }
    let mut pieces = pieces.into_iter();
    let mut held = pieces.next().ok_or(luminus_kernel::Wrong::Malformed)?;
    for other in pieces {
        held = joined(check, node, held, other)?;
    }
    match asked.roles.part {
        Some(part) => part_taken(check, node, asked, address, held, part, moves),
        None => Ok(Taken::Held(held)),
    }
}

/// Whether a request is for an `Access`, which a mend gives.
fn asks_access(check: &mut Elaborator<'_>, asked: &Asked) -> bool {
    role_head(check, Role::Access).is_some_and(|access| asked.head == access)
}

/// Whether a token is an `Access`, which is cut with its shell.
fn is_access(check: &mut Elaborator<'_>, held: &Held) -> Elab<bool> {
    Ok(match read(check, held.type_)? {
        Some(asked) => asks_access(check, &asked),
        None => false,
    })
}

/// A token proved at the address asked: the proof where its address does
/// not convert, and whether it answers where some address converts.
pub(super) type AtAddress = (Held, Option<Value>, bool);

/// A token above the address asked, with the steps down to it.
pub(super) type Above = (Held, Vec<crate::addresses::Step>);

/// A token compared with the address asked: kept among those proved the
/// same, with the proof where its address does not convert and whether it
/// answers where some address converts, which one of the class of the
/// address does (`linked`); among those above it, with the steps down to
/// it; among those it covers, a piece of what is asked; or its doubt kept
/// where it is neither the same nor apart.
#[allow(clippy::too_many_arguments)]
pub(super) fn compare(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    (at, address): (usize, Value),
    held: Held,
    linked: bool,
    (same, below, covered, overlapping): (
        &mut Vec<AtAddress>,
        &mut Vec<Above>,
        &mut Vec<Held>,
        &mut Vec<Held>,
    ),
    doubt: &mut Option<String>,
) -> Elab<()> {
    use crate::addresses::Relation;
    let theirs = argument_of(check, held.type_, at)?;
    let asked_address = crate::addresses::read(check, address)?;
    let held_address = crate::addresses::read(check, theirs)?;
    match crate::addresses::relation(check, node, &asked_address, &held_address)? {
        Relation::Same => {
            same.push((held, None, true));
            return Ok(());
        }
        Relation::Inside(steps) => {
            below.push((held, steps));
            return Ok(());
        }
        Relation::Covers => {
            covered.push(held);
            return Ok(());
        }
        Relation::Apart => return Ok(()),
        Relation::Overlap => {
            overlapping.push(held);
            return Ok(());
        }
        Relation::Doubt(why) => {
            doubt.get_or_insert(why);
            return Ok(());
        }
        Relation::Stopped(spent) => return Err(budget(check, node, spent)),
        // Two roots no link reads as one, under steps: neither proved the
        // same nor apart.
        Relation::Other
            if !linked && (!asked_address.steps.is_empty() || !held_address.steps.is_empty()) =>
        {
            doubt.get_or_insert_with(String::new);
            return Ok(());
        }
        // Decided equality compares the two addresses whole, and writes
        // the proof the cast reads.
        Relation::Equal | Relation::Other => {}
    }
    match same_argument(check, node, asked.types[at], theirs, address, true)? {
        Same::Converts => same.push((held, None, true)),
        Same::Proved(proof) => same.push((held, Some(proof), linked)),
        Same::Apart => {}
        Same::Doubt(why) => {
            doubt.get_or_insert(why);
        }
        // Asked with `apart`, a decision that waits is in doubt.
        Same::Waits(_) => {
            doubt.get_or_insert_with(String::new);
        }
        Same::Stopped(spent) => return Err(budget(check, node, spent)),
    }
    Ok(())
}

/// A token cut down to the address a request asks, one step at a time,
/// each by the cut of its kind (`addresses.rs`, The steps): a field step
/// by the cut of the record, the piece at the cell of the field.
pub(super) fn cut_down(
    check: &mut Elaborator<'_>,
    node: Node,
    held: Held,
    steps: &[crate::addresses::Step],
) -> Elab<Held> {
    use crate::addresses::Step;
    let mut held = held;
    for &step in steps {
        let asked = match step {
            Step::Field(asked) => asked,
            // A cell of a some-type is taken at a view of it: empty at
            // any values, full at the values its content packs alone.
            Step::View(values) => {
                let Some([some, at, ..]) = check.access_parts(held.type_)? else {
                    return Err(missing(check, node, None, None));
                };
                let values = (0..values.count())
                    .map(|position| check.argument_at(values, position))
                    .collect::<Result<Vec<_>, _>>()?;
                let view = crate::pieces::view_address(check, at, some, &values)?;
                held = match into_view(check, node, &held, view)? {
                    Some(viewed) => viewed,
                    None => return Err(missing(check, node, None, None)),
                };
                continue;
            }
            Step::Retype(to) => {
                held = match super::reinterpreted::cut_by(check, node, held, to)? {
                    Some(piece) => piece,
                    None => return Err(missing(check, node, None, None)),
                };
                continue;
            }
            Step::Cell(_) | Step::Range { .. } => {
                held = match super::sliced::cut_by(check, node, held, step)? {
                    Some(piece) => piece,
                    None => return Err(missing(check, node, None, None)),
                };
                continue;
            }
        };
        // An access is cut with its shell; a token of another former with
        // its shell through its instance of `Shelled`, or with none
        // through its instance of `Divisible`.
        let shelled = match is_access(check, &held)? {
            true => Some(crate::pieces::cut(check, node, &held)?),
            false => super::divided::cut_shelled(check, node, &held)?,
        };
        let pieces: Vec<(luminus_kernel::FieldAt, Held)> = match shelled {
            Some(pieces) => pieces
                .into_iter()
                .filter_map(|(piece, piece_held)| match piece {
                    luminus_kernel::Piece::Cell { field, .. } => Some((field, piece_held)),
                    luminus_kernel::Piece::Token { .. } => None,
                })
                .collect(),
            None => match super::divided::cut_through(check, node, &held)? {
                Some(pieces) => pieces,
                None => return Err(missing(check, node, None, None)),
            },
        };
        let Some(piece) = pieces
            .into_iter()
            .find_map(|(field, piece_held)| (field == asked).then_some(piece_held))
        else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        held = piece;
    }
    Ok(held)
}

/// A token cast to the arguments a request fixes at `positions`, along
/// the proofs that each is the same as its own, bound in front with no
/// name.
pub(super) fn cast_to(
    check: &mut Elaborator<'_>,
    node: Node,
    held: Held,
    asked: &Asked,
    positions: &[usize],
) -> Elab<Held> {
    let fit = super::request::Fit {
        held,
        proved: positions.to_vec(),
        logged: Vec::new(),
    };
    cast_fit(check, node, fit, asked)
}

/// A candidate that answers a request cast to the request's arguments:
/// along the steps a log's laws show where it answers at a log, to the
/// request's index with the entries it holds in the place of what the
/// request left open (`log_entries::answers`), then as
/// `cast_to` at the positions proved the same.
pub(super) fn cast_fit(
    check: &mut Elaborator<'_>,
    node: Node,
    fit: super::request::Fit,
    asked: &Asked,
) -> Elab<Held> {
    let super::request::Fit {
        held,
        proved,
        logged,
    } = fit;
    let mut expected = held.type_;
    let mut steps = Vec::new();
    for (position, index, rest, taken) in logged {
        // What the request left open in the place of the entries is
        // given them: no comparison of the two indices fixes it, since
        // `join` computes on the entries.
        super::found_for_last(check, rest, taken.entry)?;
        expected = check.replaced(
            expected,
            &[
                luminus_kernel::Step::Unfold,
                luminus_kernel::Step::Argument(position as u32),
            ],
            index,
        )?;
        steps.extend(taken.steps);
    }
    for &position in &proved {
        expected = check.replaced(
            expected,
            &[
                luminus_kernel::Step::Unfold,
                luminus_kernel::Step::Argument(position as u32),
            ],
            asked.arguments[position],
        )?;
    }
    // The token is used where the cast stands, as a move uses it: cast
    // first along what a log's laws show, then along what is proved the
    // same.
    let local = cast_in_front(
        check,
        node,
        &move |check| {
            let token = written(check, &held)?;
            crate::casts::cast_along(check, node, token, &steps)
        },
        expected,
    )?;
    held_local(check, local)
}

/// A part, a token or a fact that `walk` walks, cast to `expected` along
/// the proofs that tell its type from it, bound in front of the
/// statement in work with no name: the local bound. The part and its
/// cast stand as the value of that name, held as its type holds it,
/// whatever position the statement in work stands in.
pub(super) fn cast_in_front(
    check: &mut Elaborator<'_>,
    node: Node,
    walk: &(dyn Fn(&mut Elaborator<'_>) -> Elab<Typed> + Sync),
    expected: Value,
) -> Elab<Local> {
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    let made = crate::front::write_in_front(check, statement, (), |check, ()| {
        let began = check.began();
        // Walked apart, as the value of the name, which stands where the
        // statement in front takes it.
        let cast = check.walked_apart(|check| {
            check
                .given_to_name(expected, |check| {
                    let part = walk(check)?;
                    match crate::casts::cast_where_equal(check, node, part, expected)? {
                        Ok(cast) => Ok(cast),
                        Err(_) => Err(Stop::from(luminus_kernel::Wrong::Malformed)),
                    }
                })
                .map_err(Stop::from)
                .and_then(|cast| cast)
        })?;
        crate::front::opened(check, node, &began, cast, 1)
    })?;
    match made.as_deref() {
        Some(&[local]) => Ok(local),
        _ => Err(no_room(check, node)),
    }
}

/// The token a `tracked` field of the record in the cell at `address`
/// holds, out of the content of the access there by its cut
/// (`language/memory.md`, A record in a cell): of the access at the
/// address, or of one above it cut down to it. None where no access in
/// scope covers the address. O(the accesses in scope).
pub(crate) fn token_of_field(
    check: &mut Elaborator<'_>,
    node: Node,
    address: Value,
    field: u32,
) -> Elab<Option<Held>> {
    use crate::addresses::Relation;
    let Some(access) = role_head(check, Role::Access) else {
        return Ok(None);
    };
    let asked = crate::addresses::read(check, address)?;
    let (live, _) = candidates(check, (&access, None))?;
    for held in live {
        let Some([_, theirs, _, _]) = check.access_parts(held.type_)? else {
            continue;
        };
        let theirs = crate::addresses::read(check, theirs)?;
        let held = match crate::addresses::relation(check, node, &asked, &theirs)? {
            Relation::Same => held,
            Relation::Inside(steps) => cut_down(check, node, held, &steps)?,
            Relation::Stopped(spent) => return Err(budget(check, node, spent)),
            Relation::Equal
            | Relation::Covers
            | Relation::Apart
            | Relation::Overlap
            | Relation::Doubt(_)
            | Relation::Other => continue,
        };
        for (piece, piece_held) in crate::pieces::cut(check, node, &held)? {
            if let luminus_kernel::Piece::Token { field: taken, .. } = piece
                && taken == field
            {
                return Ok(Some(piece_held));
            }
        }
        return Ok(None);
    }
    Ok(None)
}

/// Which tokens `at_address` reads, and where it reads them
/// (`shapes::Stands`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Reach {
    /// Those at the address, where the step stands: a part of a loop's
    /// head an address rests on is kept (`addresses::same`).
    At,
    /// Those at it or above it, where the step stands, by the relation
    /// of two addresses, which asks the arithmetic (`addresses::relation`).
    AtOrAbove,
    /// Those at it, as it stands: a token whose address waits on a part
    /// of a loop's head not decided yet is not compared, and that part is
    /// what the reading rests on (`Placed::rests_on`). A reader whose "no"
    /// proves less reads so, as a fact of tokens does (`token_facts.rs`).
    AtAsItStands,
}

/// The tokens `at_address` found: those no use on the path spent, those
/// spent, and, as it stands, the part of a loop's head the reading rests
/// on.
pub(crate) struct Placed {
    pub(crate) live: Vec<Held>,
    pub(crate) spent: Vec<Held>,
    pub(crate) rests_on: Option<luminus_terms::Unknown>,
}

/// The tokens in scope at an address, innermost first: those no use on
/// the path spent, and those spent. The one reader of what is at an
/// address by its root: the tokens of the roots of its class
/// (`request.rs`, `of_class`), each address read through what its root
/// is bound to and compared with the one asked, so a token kept under one
/// name an equation binds to an address is found under another bound to
/// the same. A token at it is one whose address is the same as written
/// (`addresses::same`), which asks the arithmetic nothing; one above it,
/// where `reach` asks it, is found by the relation of two addresses
/// (`addresses.rs`). O(the tokens of the class), each one comparison of
/// two addresses.
pub(crate) fn at_address(
    check: &mut Elaborator<'_>,
    node: Node,
    address: Value,
    reach: Reach,
) -> Elab<Placed> {
    use crate::addresses::Relation;
    let mut placed = Placed {
        live: Vec::new(),
        spent: Vec::new(),
        rests_on: None,
    };
    let Value::Local(root) = crate::addresses::root(check, address)? else {
        return Ok(placed);
    };
    let tokens = of_class(check, crate::addresses::Root::Local(root))?;
    let (live, spent) = sorted(check, tokens)?;
    let asked = crate::addresses::read(check, address)?;
    let mut rests_on = None;
    let mut found = |check: &mut Elaborator<'_>, tokens: Vec<Held>| -> Elab<Vec<Held>> {
        let mut found = Vec::new();
        for held in tokens {
            let Some(theirs) = address_of(check, held.type_)? else {
                continue;
            };
            let theirs = crate::addresses::read(check, theirs)?;
            let at = match reach {
                Reach::At => crate::addresses::same(
                    check,
                    crate::shapes::Stands::WhereTheStepStands,
                    &asked,
                    &theirs,
                )?,
                Reach::AtAsItStands => {
                    if let Some(part) = crate::heads::waiting_on_part(check, theirs.root)? {
                        rests_on.get_or_insert(part);
                        continue;
                    }
                    crate::addresses::same(
                        check,
                        crate::shapes::Stands::AsItStands,
                        &asked,
                        &theirs,
                    )?
                }
                Reach::AtOrAbove => {
                    match crate::addresses::relation(check, node, &asked, &theirs)? {
                        Relation::Same | Relation::Inside(_) => true,
                        Relation::Stopped(spent) => return Err(budget(check, node, spent)),
                        _ => false,
                    }
                }
            };
            if at {
                found.push(held);
            }
        }
        Ok(found)
    };
    placed.live = found(check, live)?;
    placed.spent = found(check, spent.into_iter().map(|(held, _)| held).collect())?;
    placed.rests_on = rests_on;
    Ok(placed)
}

/// The content the innermost access in scope at an address holds, a
/// local or a field of one, spent or not; none where none is.
pub(crate) fn held_at(
    check: &mut Elaborator<'_>,
    node: Node,
    address: Value,
) -> Elab<Option<Value>> {
    let Placed { live, spent, .. } = at_address(check, node, address, Reach::At)?;
    for held in live.into_iter().chain(spent) {
        if let Some((_, content)) = access_parts(check, held.type_)? {
            return Ok(Some(content));
        }
    }
    Ok(None)
}

/// The part of the access at `address`, or above it, that no use on the
/// path spent; none where no access is there.
pub(crate) fn access_part_at(
    check: &mut Elaborator<'_>,
    node: Node,
    address: Value,
) -> Elab<Option<Value>> {
    let live = at_address(check, node, address, Reach::AtOrAbove)?.live;
    for held in live {
        if let Some([_, _, _, part]) = check.access_parts(held.type_)? {
            return Ok(Some(part));
        }
    }
    Ok(None)
}

/// The constructor a token at the cell of type `of` at `address`
/// states: by the content of the access there, or else by the shell of a
/// cut there, which keeps the constructor it was cut or started at; none
/// where no token at it states one (`language/memory.md`, A variant in a
/// cell).
pub(crate) fn stated_constructor(
    check: &mut Elaborator<'_>,
    node: Node,
    of: Value,
    address: Value,
) -> Elab<Option<u32>> {
    let live = at_address(check, node, address, Reach::At)?.live;
    for held in live {
        if let Some([_, _, content, _]) = check.access_parts(held.type_)? {
            return crate::heads::content_constructor(check, of, content);
        }
        if let Some([_, _, content, _, _, kept, _]) = check.shell_parts(held.type_)? {
            return Ok(match crate::heads::kept_constructor(check, kept)? {
                Some(kept) => Some(kept),
                None => crate::heads::content_constructor(check, of, content)?,
            });
        }
    }
    Ok(None)
}

/// The type of an `Access` with its content `.Initialized(value)` in
/// place of the one it has, the content held of type `held`; none for
/// any other type.
pub(crate) fn access_holding(
    check: &mut Elaborator<'_>,
    type_: Value,
    held: Value,
    value: Value,
) -> Elab<Option<Value>> {
    if access_parts(check, type_)?.is_none() {
        return Ok(None);
    }
    let Some((_, Some(arguments))) =
        crate::shapes::called(check, crate::shapes::Stands::WhereTheStepStands, type_)?
    else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    let Some((block, member)) = check.elaboration.role(Role::Content) else {
        return Ok(None);
    };
    let Some(initialized) = check
        .elaboration
        .constructors(Some(block), member)
        .and_then(|constructors| constructors.get(1))
        .map(|constructor| constructor.member)
    else {
        return Ok(None);
    };
    let target = check.writer_mut().import(block, initialized);
    values[2] = crate::unify::applied(
        check,
        luminus_kernel::Callee::Member(target),
        &[held, value],
    )?
    .0;
    memory_value(check, Role::Access, &values)
}

/// The address of an `Access`; none for any other type.
pub(crate) fn access_address(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<Value>> {
    Ok(access_parts(check, type_)?.map(|(at, _)| at))
}

/// The address and the content of an `Access`; none for any other type,
/// as the kernel knows it (`Check::access_parts`).
pub(super) fn access_parts(
    check: &mut Elaborator<'_>,
    type_: Value,
) -> Elab<Option<(Value, Value)>> {
    Ok(check
        .access_parts(type_)?
        .map(|[_, at, content, _]| (at, content)))
}
