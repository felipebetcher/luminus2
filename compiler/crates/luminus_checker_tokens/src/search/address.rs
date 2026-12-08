//! A request answered by its address: the candidates at the address, a
//! token above it cut down to it, and a token cast to it along a proof.
//!
//! An access is cut down to a field at the constructor its content holds
//! (`language/tokens.md`, Cutting and mending; `language/memory.md`, A
//! variant in a cell): a content of another constructor gives no access to
//! the field, LUS4018, and one that is no constructor of `Content` is
//! opened first, `Full` of it a hole the stages decide and the access cast
//! to `.Initialized` of its value, LUS4005 where it is not known full
//! (`opened`).
//!
//! Time: for a request by its address, O(the tokens of its former in
//! scope) comparisons of two addresses, each a decided goal only where
//! conversion does not answer; a cut down or a cast O(the steps between
//! the two addresses), each a piece read or a proof cast in front. Space:
//! the candidates compared.

use crate::call::HowAsked;
use crate::call::Spent;
use crate::call::role_head;
use crate::moves::Taken;
use crate::moves::cases::Cased;
use crate::moves::cases::under_each_case;
use crate::moves::content_taken;
use crate::moves::frozen::thawed;
use crate::moves::held_local;
use crate::moves::joined;
use crate::moves::mend::Mended;
use crate::moves::mend::asked_content;
use crate::moves::mend::mended_at;
use crate::moves::mend::viewed::into_view;
use crate::moves::mend::viewed::viewed_back;
use crate::moves::part_taken;
use crate::moves::written;
use crate::search::Found;
use crate::search::contradiction::contradicts;
use crate::search::errors::budget;
use crate::search::errors::missing;
use crate::search::errors::no_room;
use crate::search::errors::several;
use crate::search::request::Same;
use crate::search::request::argument_of;
use crate::search::request::at_class;
use crate::search::request::by_arguments;
use crate::search::request::candidates;
use crate::search::request::of_class;
use crate::search::request::same_argument;
use crate::search::request::sorted;
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::token_requests::Asked;
use luminus_checker_asking::token_requests::Held;
use luminus_checker_asking::token_requests::address_of;
use luminus_checker_asking::token_requests::is_open;
use luminus_checker_asking::token_requests::read;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Answered as _;
use luminus_checker_state::checker::Stop;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::checker::node as at_node;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::members::Members;
use luminus_checker_state::waited::{AnswerOrWait, Waited};
use luminus_diagnostics::Code;
use luminus_diagnostics::Message;
use luminus_diagnostics::Value as Named;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Local;
use luminus_rules::Typed;
use luminus_rules::Value;

/// Where a token of the address asked went, for the note of the error
/// that it is missing: the first spent whose address converts with it.
/// Read for the words of a message, which decide nothing: one that
/// waits or is refused is not named.
#[expect(
    clippy::disallowed_methods,
    reason = "the words of a message: what waits is not named"
)]
// tidy(drops_error): the words of a message: where a missing token went, none named where that
// waits
fn went(
    check: &mut Tokens<'_, '_>,
    spent: Vec<(Held, Option<luminus_names::names::Place>)>,
    at: usize,
    address: Value,
) -> Option<luminus_names::names::Place> {
    spent.into_iter().find_map(|(held, place)| {
        let theirs = argument_of(check, held.type_, at).ok()?;
        check
            .asking()
            .converts_where_it_stands(theirs, address)
            .ok()?
            .then_some(place)
            .flatten()
    })
}

/// The answer of a former with an address.
// tidy(waits carried): passes: a move that waits passes up as a deferred request
pub(crate) fn by_address(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (type_, asked): (Value, &Asked),
    at: usize,
    asking: HowAsked<'_>,
) -> Stopping<Found> {
    let HowAsked { moves, meeting, .. } = asking;
    let address = asked.arguments[at];
    if is_open(&mut check.asking(), address)? {
        return at_open_address(check, node, asked, asking);
    }
    let Compared {
        mut same,
        mut below,
        mut covered,
        overlapping,
        mut doubt,
        spent,
    } = compared(check, node, asked, at, &asking)?;
    // A token whose address a decision could not place yet, because a
    // hypothesis it read holds an unknown, may be the one proved the same
    // once that is solved: where none is proved the same now, the request
    // waits for it (`language/syntax.md`, Unification), and nothing is
    // cut or mended meanwhile.
    if same.is_empty()
        && let Some(on) = doubt.waits
        && !contradicts(check, node)?
    {
        return Err(luminus_checker_state::checker::waits(on));
    }
    // A token that holds some of the cells asked and others is cut at the
    // edges of what is asked, and its piece inside is mended with the
    // others; one whose edges are not decided is in doubt.
    if same.is_empty() && below.is_empty() && moves {
        for held in overlapping {
            match crate::moves::sliced::inside(check, node, asked, at, held)? {
                Some(Ok(piece)) => covered.push(piece),
                Some(Err(why)) => {
                    doubt.why.get_or_insert(why);
                }
                None => {
                    doubt.why.get_or_insert_with(|| {
                        "a token in scope holds some of the cells asked and not all of them"
                            .to_string()
                    });
                }
            }
        }
    } else if !overlapping.is_empty() {
        doubt.why.get_or_insert_with(|| {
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
        let piece = match check.asking().converts_where_it_stands(theirs, address)? {
            true => piece,
            false => cast_to(check, node, piece, asked, &[at])?,
        };
        same.push((piece, None, true));
    } else if moves
        && !covered.is_empty()
        && let content = asked_content(&mut check.asking(), asked)?
        && let target = luminus_checker_asking::addresses::read(&mut check.asking(), address)?
        && let Some(mended) =
            crate::moves::sliced::mended(check, node, (asked, content), at, &target, covered)?
    {
        // Pieces of an array below the address asked, mended in order of
        // address.
        same.push((mended, None, true));
    } else if moves
        && let Some(position) = asked.roles.content
        && let target = luminus_checker_asking::addresses::read(&mut check.asking(), address)?
        && let mend = mended_at(
            check,
            node,
            (Some(asked.arguments[position]), &asked.head),
            &target,
        )?
        && !matches!(mend, Mended::NoShell)
    {
        match mend {
            Mended::Token(mended) => same.push((mended, None, true)),
            // The pieces placed do not cover what is asked: a token
            // neither proved the same nor apart is then in doubt
            // (`language/tokens.md`, The address).
            Mended::Uncovered | Mended::NoShell => {
                return Err(match doubt.why {
                    Some(why) => in_doubt(check.checker(), node, why),
                    None => missing(&mut check.asking(), node, None, (None, None)),
                });
            }
        }
    } else if moves
        && let Some([of, ..]) = check.typing().access_parts(type_)?
        && let Some(back) = crate::moves::reinterpreted::mended(check, node, (asked, at), of)?
    {
        // A cell held at another type is taken back.
        same.push((back, None, true));
    } else if moves
        && asks_access(&mut check.checker.members, asked)
        && let target = luminus_checker_asking::addresses::read(&mut check.asking(), address)?
        && let Some(back) = viewed_back(check, node, &target)?
    {
        // A cell of a some-type held at a view of it is taken back.
        same.push((back, None, true));
    } else if moves
        && !asks_access(&mut check.checker.members, asked)
        && let Some(mended) = crate::moves::divided::mended_through(check, node, type_, asked)?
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
        if doubt.why.is_some() && contradicts(check, node)? {
            return Ok(Found::Missing(None));
        }
        if let Some(why) = doubt.why {
            return Err(in_doubt(check.checker(), node, why));
        }
        // A request that takes a part it leaves open reads only: a
        // `Frozen` at the address answers it, thawed.
        if moves
            && let Some(part) = asked.roles.part
            && is_open(&mut check.asking(), asked.arguments[part])?
            && let Some(thawed) = thawed(check, node, asked, at, address)?
        {
            return Ok(Found::Token(thawed));
        }
        return Ok(Found::Missing(went(check, spent, at, address)));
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
        return Err(several(
            check.checker,
            node,
            moves,
            same.iter().map(|(held, _, _)| held),
        ));
    }
    // A piece proved at the address by no more than decided equality is
    // cast to it, a move.
    if !moves && same.iter().any(|(_, proof, _)| proof.is_some()) {
        return Err(no_room(check.checker, node));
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
        OfPieces::Taken(Taken::Held(held)) => held,
        OfPieces::Taken(Taken::Waits { held, on }) => return Ok(Found::Deferred { held, on }),
        OfPieces::Refuted => return Ok(Found::Refuted(None)),
    };
    Ok(Found::Token(match asked.roles.content {
        Some(content) => {
            match content_taken(check, node, asked, held, content, (moves, meeting))? {
                Taken::Held(held) => held,
                Taken::Waits { held, on } => return Ok(Found::Deferred { held, on }),
            }
        }
        None => held,
    }))
}

/// A request whose address is open, wholly or in part, as `Access(last,
/// 0)` with `last` a binder its call leaves out: the address chooses
/// nothing, so it is an open argument as any other, and the request is
/// answered as a former with no address is, by the candidates whose
/// fixed arguments are the same, the address matched as a pattern
/// (`by_arguments`); those must stand at one address, which the answer
/// fixes. O(the tokens of its former in scope) matches.
fn at_open_address(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    asking: HowAsked<'_>,
) -> Stopping<Found> {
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
    /// What was found where one is neither the same nor apart, or what
    /// its decision waits on.
    doubt: Undecided,
    /// Those a use on the path spent, with where.
    spent: Vec<Spent>,
}

/// The tokens of the class of the address asked compared with it; where
/// none of them is at or above it, every other token of the former,
/// which only decided equality can prove the same. A token that is no
/// candidate of the request is not compared (`HowAsked::candidate`).
/// O(the tokens of the former).
fn compared(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    at: usize,
    asking: &HowAsked<'_>,
) -> Stopping<Compared> {
    let address = asked.arguments[at];
    let (mut live, mut spent) = at_class(check, asked.key(), address)?;
    live.retain(|held| asking.candidate(held));
    let mut same = Vec::new();
    let mut below = Vec::new();
    let mut covered = Vec::new();
    let mut overlapping = Vec::new();
    let mut doubt = Undecided::default();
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
pub(crate) fn mended_below(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    at: usize,
) -> Stopping<Option<Held>> {
    let Compared {
        mut covered,
        overlapping,
        ..
    } = compared(
        check,
        node,
        asked,
        at,
        &HowAsked {
            moves: true,
            given: None,
            taken: &[],
            meeting: false,
        },
    )?;
    for held in overlapping {
        match crate::moves::sliced::inside(check, node, asked, at, held)?
            .and_then(|inside| inside.answer())
        {
            Some(piece) => covered.push(piece),
            None => return Ok(None),
        }
    }
    if covered.is_empty() {
        return Ok(None);
    }
    let target = luminus_checker_asking::addresses::read(&mut check.asking(), asked.arguments[at])?;
    crate::moves::sliced::mended(check, node, (asked, None), at, &target, covered)
}

/// What the comparisons of a request with the tokens in scope left
/// undecided: what the arithmetic found where one is neither the same nor
/// apart, and the unknown a decision waited on, where one did.
#[derive(Default)]
pub(crate) struct Undecided {
    pub(crate) why: Option<String>,
    pub(crate) waits: Option<luminus_rules::terms::Unknown>,
}

impl Undecided {
    /// A decision that waited on `on`: where no token answers, the
    /// request waits for it (`language/syntax.md`, Unification).
    fn waited(&mut self, on: luminus_rules::terms::Unknown) {
        self.waits.get_or_insert(on);
    }
}

/// LUS4008: a token in scope at an address neither proved the same as
/// the one asked nor apart from it, with what the arithmetic found.
pub(crate) fn in_doubt(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
    why: String,
) -> Stop {
    if crate::search::errors::rests_on_a_failure(check) {
        return Stop::Reported;
    }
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
    check.error(Code::AddressesNeitherSameNorApart, at_node(node), message)
}

/// What a request takes of the pieces at what it asks
/// (`taken`): what it takes of a token, or nothing, where the scope
/// contradicts and the contradiction answers (`Found::Refuted`).
pub(crate) enum OfPieces {
    Taken(Taken),
    Refuted,
}

/// What a request takes of the pieces that answer it, each at what it
/// asks but its part (`language/tokens.md`, What a request takes): where
/// it fixes its part and exactly one piece holds that part, that piece,
/// and nothing is joined (The search: exactly one candidate answers, or
/// pieces that together cover what is asked); otherwise the pieces joined
/// into one, and the part asked taken of it. With no move, as where its
/// statement ends, nothing is joined: several pieces that each answer as
/// they stand, of a part left open or several holding the part fixed,
/// are several answers, and pieces none of which holds the part fixed
/// answer only by a join. A former with no part has one piece. O(the
/// pieces) comparisons of parts and joins.
pub(crate) fn taken(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    address: Option<Value>,
    mut pieces: Vec<Held>,
    moves: bool,
) -> Stopping<OfPieces> {
    // The pieces that answer the part fixed alone, where several are
    // held: a request takes `q` of a held `p` where `q <= p` is proved
    // (`language/tokens.md`, What a request takes). Several that answer
    // are several answers, whatever moves may do, and one is taken alone;
    // pieces are joined only where none answers alone, the pieces that
    // together cover what is asked (The search). Where a comparison waits
    // nothing is decided here. The piece taken alone is taken by the
    // comparison made here, which is not made again.
    let mut holding = None;
    let mut compared = None;
    if pieces.len() > 1
        && let Some(part) = asked.roles.part
        && !is_open(&mut check.asking(), asked.arguments[part])?
    {
        let mut alone = Vec::new();
        let mut parts = Vec::new();
        let mut waits = false;
        for (index, held) in pieces.iter().enumerate() {
            match Waited::keeping(crate::moves::part_compared(check, node, asked, held, part))? {
                AnswerOrWait::Answer(crate::moves::Parts::Short) => {}
                AnswerOrWait::Answer(answers) => {
                    alone.push(index);
                    parts.push(answers);
                }
                AnswerOrWait::Waits(_) => waits = true,
            }
        }
        if !waits {
            match alone[..] {
                [] => {}
                [one] => {
                    let piece = pieces.swap_remove(one);
                    pieces = vec![piece];
                    compared = parts.pop();
                }
                // Where the scope contradicts, decided arithmetic proves
                // every part below any: the contradiction answers, and no
                // token is taken (Where the hypotheses contradict).
                _ if contradicts(check, node)? => return Ok(OfPieces::Refuted),
                _ => {
                    return Err(several(
                        check.checker,
                        node,
                        moves,
                        alone.iter().map(|&at| &pieces[at]),
                    ));
                }
            }
        }
        holding = Some(alone);
    }
    if !moves && pieces.len() > 1 {
        return Err(match holding {
            None => several(check.checker, node, moves, pieces.iter()),
            Some(holds) if holds.is_empty() => no_room(check.checker, node),
            Some(holds) => several(
                check.checker,
                node,
                moves,
                holds.iter().map(|&at| &pieces[at]),
            ),
        });
    }
    let mut pieces = pieces.into_iter();
    let mut held = pieces.next().ok_or(luminus_rules::Wrong::malformed())?;
    for other in pieces {
        held = joined(check, node, held, other)?;
    }
    match (asked.roles.part, compared) {
        (Some(part), Some(compared)) => {
            crate::moves::part_taken_as(check, node, asked, (address, held, part), compared, moves)
        }
        (Some(part), None) => part_taken(check, node, asked, address, held, part, moves),
        (None, _) => Ok(Taken::Held(held)),
    }
    .map(OfPieces::Taken)
}

/// Whether a request is for an `Access`, which a mend gives.
fn asks_access(check: &mut Members<'_>, asked: &Asked) -> bool {
    role_head(&mut *check, Role::Access).is_some_and(|access| asked.head == access)
}

/// Whether a token is an `Access`, which is cut with its shell.
fn is_access(check: &mut Asking<'_, '_>, held: &Held) -> Stopping<bool> {
    Ok(match read(check, held.type_)? {
        Some(asked) => asks_access(&mut check.checker.members, &asked),
        None => false,
    })
}

/// A token proved at the address asked: the proof where its address does
/// not convert, and whether it answers where some address converts.
type AtAddress = (Held, Option<Value>, bool);

/// A token above the address asked, with the steps down to it.
type Above = (Held, Vec<luminus_checker_asking::addresses::Step>);

/// A token compared with the address asked: kept among those proved the
/// same, with the proof where its address does not convert and whether it
/// answers where some address converts, which one of the class of the
/// address does (`linked`); among those above it, with the steps down to
/// it; among those it covers, a piece of what is asked; or its doubt kept
/// where it is neither the same nor apart.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compare(
    check: &mut Tokens<'_, '_>,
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
    doubt: &mut Undecided,
) -> Stopping<()> {
    use crate::search::relation::Relation;
    let theirs = argument_of(check, held.type_, at)?;
    let asked_address = luminus_checker_asking::addresses::read(&mut check.asking(), address)?;
    let held_address = luminus_checker_asking::addresses::read(&mut check.asking(), theirs)?;
    // A token whose relation waits answers nothing where another is the
    // same: what it waits on is kept, as a doubt is (`Undecided`), and the
    // request waits on it where no token answers (`by_address`).
    let relation = match Waited::keeping(crate::search::relation::relation(
        check,
        node,
        &asked_address,
        &held_address,
    ))? {
        AnswerOrWait::Answer(relation) => relation,
        AnswerOrWait::Waits(on) => {
            doubt.waited(on);
            return Ok(());
        }
    };
    match relation {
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
            doubt.why.get_or_insert(why);
            return Ok(());
        }
        Relation::Stopped(spent) => return Err(budget(check.checker, node, spent)),
        // Decided equality compares the two addresses whole, and writes
        // the proof the cast reads.
        Relation::Equal | Relation::Other => {}
    }
    let compared = match Waited::keeping(same_argument(
        check,
        node,
        asked.types[at],
        theirs,
        address,
        true,
    ))? {
        AnswerOrWait::Answer(compared) => compared,
        // A decision that waits is read again once what it waits on is
        // solved, where no token answers now.
        AnswerOrWait::Waits(on) => {
            doubt.waited(on);
            return Ok(());
        }
    };
    match compared {
        Same::Converts => same.push((held, None, true)),
        Same::Proved(proof) => same.push((held, Some(proof), linked)),
        Same::Apart => {}
        Same::Doubt(why) => {
            doubt.why.get_or_insert(why);
        }
        Same::Stopped(spent) => return Err(budget(check.checker, node, spent)),
    }
    Ok(())
}

/// A token cut down to the address a request asks, one step at a time,
/// each by the cut of its kind (`luminus_checker_asking`, `addresses.rs`, The steps): a field step
/// by the cut of the record, the piece at the cell of the field.
pub(crate) fn cut_down(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: Held,
    steps: &[luminus_checker_asking::addresses::Step],
) -> Stopping<Held> {
    use luminus_checker_asking::addresses::Step;
    let mut held = held;
    for &step in steps {
        let asked = match step {
            Step::Field(asked) => asked,
            // A cell of a some-type is taken at a view of it: empty at
            // any values, full at the values its content packs alone.
            Step::View(values) => {
                let Some([some, at, ..]) = check.typing().access_parts(held.type_)? else {
                    return Err(missing(&mut check.asking(), node, None, (None, None)));
                };
                let values = (0..values.count())
                    .map(|position| {
                        check
                            .checker
                            .rules
                            .converting()
                            .argument_at(values, position)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let view = crate::moves::mend::pieces::view_address(check, at, some, &values)?;
                held = match into_view(check, node, &held, view)? {
                    Some(viewed) => viewed,
                    None => return Err(missing(&mut check.asking(), node, None, (None, None))),
                };
                continue;
            }
            Step::Retype(to) => {
                held = match crate::moves::reinterpreted::cut_by(check, node, held, to)? {
                    Some(piece) => piece,
                    None => return Err(missing(&mut check.asking(), node, None, (None, None))),
                };
                continue;
            }
            Step::Cell(_) | Step::Range { .. } => {
                held = match crate::moves::sliced::cut_by(check, node, held, step)? {
                    Some(piece) => piece,
                    None => return Err(missing(&mut check.asking(), node, None, (None, None))),
                };
                continue;
            }
        };
        // An access is cut at the constructor its content holds: a
        // content that is no constructor of `Content` is opened first,
        // and one of another constructor than the field's gives no access
        // to it (`language/tokens.md`, Cutting and mending;
        // `language/memory.md`, A variant in a cell).
        if is_access(&mut check.asking(), &held)? {
            held = match at_its_constructor(check, node, held, asked)? {
                Some(held) => held,
                None => return Err(missing(&mut check.asking(), node, None, (None, None))),
            };
        }
        // An access is cut with its shell; a token of another former with
        // its shell through its instance of `Shelled`, or with none
        // through its instance of `Divisible`.
        let shelled = match is_access(&mut check.asking(), &held)? {
            true => Some(crate::moves::mend::pieces::cut(check, node, &held)?),
            false => crate::moves::divided::cut_shelled(check, node, &held)?,
        };
        let pieces: Vec<(luminus_rules::FieldAt, Held)> = match shelled {
            Some(pieces) => pieces
                .into_iter()
                .filter_map(|(piece, piece_held)| match piece {
                    luminus_rules::Piece::Cell { field, .. } => Some((field, piece_held)),
                    luminus_rules::Piece::Token { .. } => None,
                })
                .collect(),
            None => match crate::moves::divided::cut_through(check, node, &held)? {
                Some(pieces) => pieces,
                None => return Err(missing(&mut check.asking(), node, None, (None, None))),
            },
        };
        let Some(piece) = pieces
            .into_iter()
            .find_map(|(field, piece_held)| (field == asked).then_some(piece_held))
        else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        held = piece;
    }
    Ok(held)
}

/// An access to be cut at the field `asked`, as its content allows: as
/// it is where the content is `.Uninitialized` or holds the field's
/// constructor; none where it holds another; opened where it is no
/// constructor of `Content` (`opened`). O(1) beside the opening.
fn at_its_constructor(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: Held,
    asked: luminus_rules::FieldAt,
) -> Stopping<Option<Held>> {
    let Some([of, _, content, _]) = check.typing().access_parts(held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let stands = luminus_checker_asking::shapes::Stands::WhereTheStepStands;
    match luminus_checker_asking::heads::content_value(&mut check.asking(), stands, content)? {
        Some(None) => Ok(Some(held)),
        Some(Some(_)) => {
            match luminus_checker_asking::heads::content_constructor(
                &mut check.asking(),
                of,
                content,
            )? {
                Some(constructor) if constructor != asked.constructor() => Ok(None),
                Some(_) | None => Ok(Some(held)),
            }
        }
        None => opened(check, node, held).map(Some),
    }
}

/// An access whose content is no constructor of `Content`, opened
/// (`language/tokens.md`, Cutting and mending): `Full` of the content a
/// hole, which the stages decide where the statement ends from a fact,
/// from `Filled` of its value or as a cell of an array in hand, and
/// LUS4005 where none answers; what its proof gives bound in front, its
/// value, `Filled` of it and `same: content == .Initialized(value)`
/// (`full_content_is_initialized_filled_value`), so that the content
/// asked back is met along `same` in scope; and the access cast along
/// `same`, bound in front with no name. O(1) beside the cast.
// tidy(decides write_in_front): a content that is no constructor opened before its access is cut by
// field: what the proof that it is full gives bound in front, as a binding of the source is
fn opened(check: &mut Tokens<'_, '_>, node: Node, held: Held) -> Stopping<Held> {
    let Some([of, _, content, _]) = check.typing().access_parts(held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let why = "a content that is no constructor, opened where it is full";
    let lemma = check
        .checker
        .needed(Role::FullContentIsInitialized, at_node(node), why)?;
    let at = at_node(node);
    // The type of what it gives, at the cell type and the content: its
    // result, which reads no proof.
    let target = lemma.target(check.checker);
    let (_, lemma_type) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[],
    )?;
    let mut telescope = check.checker.rules.converting().telescope(lemma_type)?;
    luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, of)?;
    luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, content)?;
    check.checker.rules.converting().bind(&mut telescope)?;
    let gives = check.checker.rules.converting().result(&telescope)?;
    // Bound in front held as its type holds it, erased, as a binding of
    // the source is: the cell type and the content as they stand, and the
    // proof that it is full a hole at the binder's type, `Full(content)`.
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Err(no_room(check.checker, node));
    };
    let made = crate::in_front::write_in_front(check, statement, (), |check, ()| {
        let began = check.checker.rules.counting().began();
        let typed = luminus_rules::Typing::part_apart(check, |check| {
            luminus_rules::Typing::given_to_name(check, gives, |check| {
                let head =
                    luminus_checker_asking::library::mentioned(check.asking().checker, lemma)?;
                let subject = check.checker.rules.counting().subject();
                crate::call::checked::called(check, head, &subject, 3, |check, parameter| {
                    match parameter.position {
                        0 => Ok::<_, Stop>(check.checker.rules.writing().written_typed(of)?),
                        1 => Ok(check.checker.rules.writing().written_typed(content)?),
                        _ => Ok(luminus_checker_asking::unify::unknown_at(
                            check.checker(),
                            parameter.expected,
                            at,
                            luminus_checker_state::unknowns::Purpose::Hole,
                        )?
                        .1),
                    }
                })
            })
            .map_err(Stop::from)
            .and_then(|typed| typed)
        })?;
        crate::in_front::opened(check, node, began, typed, 3)
    })?;
    let Some(&[value, _, same]) = made.as_deref() else {
        return Err(no_room(check.checker, node));
    };
    // The lemma's row names `Content`.
    let content = check
        .checker
        .members
        .proved(Role::Content, Role::FullContentIsInitialized)?;
    let initialized = crate::moves::mend::pieces::constructor_at(
        &mut check.asking(),
        content,
        luminus_rules::enumerations::ContentForm::Initialized.number(),
        &[of, Value::local(value)],
    )?;
    let content_type =
        luminus_checker_asking::library::applied(&mut check.asking(), content, &[of])?;
    // The content is the third argument of `Access(T, at, content, part)`.
    let path = vec![
        luminus_rules::Step::Unfold,
        luminus_rules::Step::Argument(2),
    ];
    let expected = check.typing().replaced(held.type_, &path, initialized)?;
    let step = luminus_checker_asking::heads::Along {
        path,
        of: content_type,
        to: initialized,
        proof: Value::local(same),
    };
    let has = held.type_;
    let local = cast_in_front(
        check,
        node,
        &move |check| written(check, &held),
        std::slice::from_ref(&step),
        (has, expected),
    )?;
    held_local(&mut check.checker.rules, local)
}

/// A token cast to the arguments a request fixes at `positions`, along
/// the proofs that each is the same as its own, bound in front with no
/// name.
pub(crate) fn cast_to(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: Held,
    asked: &Asked,
    positions: &[usize],
) -> Stopping<Held> {
    let fit = crate::search::request::Fit {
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
pub(crate) fn cast_fit(
    check: &mut Tokens<'_, '_>,
    node: Node,
    fit: crate::search::request::Fit,
    asked: &Asked,
) -> Stopping<Held> {
    let crate::search::request::Fit {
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
        crate::call::found_for_last(check, rest, taken.entry)?;
        expected = check.typing().replaced(
            expected,
            &[
                luminus_rules::Step::Unfold,
                luminus_rules::Step::Argument(position as u32),
            ],
            index,
        )?;
        steps.extend(taken.steps);
    }
    for &position in &proved {
        expected = check.typing().replaced(
            expected,
            &[
                luminus_rules::Step::Unfold,
                luminus_rules::Step::Argument(position as u32),
            ],
            asked.arguments[position],
        )?;
    }
    // The token is used where the cast stands, as a move uses it: cast
    // first along what a log's laws show, then along what is proved the
    // same.
    let has = held.type_;
    let local = cast_in_front(
        check,
        node,
        &move |check| written(check, &held),
        &steps,
        (has, expected),
    )?;
    held_local(&mut check.checker.rules, local)
}

/// A part, a token or a fact that `walk` walks, of the type `has`, cast
/// along `steps` a search found and then to `expected` along the proofs
/// that tell the two apart, bound in front of the statement in work with
/// no name: the local bound. The casts are planned first, and each proof
/// written out is named in front then (`proof_casts.rs`, `named_proofs`),
/// before the statement of the cast begins. The part and its casts stand
/// as the value of that name, held as its type holds it, whatever
/// position the statement in work stands in.
// tidy(decides write_in_front): a token or a fact cast to the arguments a request fixes, a
// statement in front that uses the token as a move does
pub(crate) fn cast_in_front<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    walk: &(dyn Fn(&mut L) -> Stopping<Typed> + Sync),
    steps: &[luminus_checker_asking::heads::Along],
    (has, expected): (Value, Value),
) -> Stopping<Local> {
    let Some(statement) = crate::in_front::statement_began(check.tokens().tokens) else {
        return Err(no_room(check.tokens().checker, node));
    };
    let (mut casts, along) = crate::call::proof_casts::planned_along(check.checker(), has, steps)?;
    let Some(equal) =
        crate::call::proof_casts::planned_where_equal(&mut check.tokens(), node, along, expected)?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    casts.extend(equal);
    crate::call::proof_casts::named_proofs(&mut check.tokens(), node, &mut casts)?;
    let made = crate::in_front::write_in_front(check, statement, (), |check, ()| {
        let began = check.checker().rules.counting().began();
        // Walked apart, as the value of the name, which stands where the
        // statement in front takes it.
        let cast = luminus_rules::Typing::part_apart(check, |check| {
            luminus_rules::Typing::given_to_name(check, expected, |check| {
                let part = walk(check)?;
                crate::call::proof_casts::casts_over(&mut check.tokens(), node, &casts, part)
            })
            .map_err(Stop::from)
            .and_then(|cast| cast)
        })?;
        crate::in_front::opened(&mut check.tokens(), node, began, cast, 1)
    })?;
    match made.as_deref() {
        Some(&[local]) => Ok(local),
        _ => Err(no_room(check.tokens().checker, node)),
    }
}

/// The token a `tracked` field of the record in the cell at `address`
/// holds, out of the content of the access there by its cut
/// (`language/memory.md`, A record in a cell): of the access at the
/// address, or of one above it cut down to it. None where no access in
/// scope covers the address. O(the accesses in scope).
pub fn token_of_field(
    check: &mut Tokens<'_, '_>,
    node: Node,
    address: Value,
    field: u32,
) -> Stopping<Option<Held>> {
    use crate::search::relation::Relation;
    let Some(access) = role_head(&mut check.checker.members, Role::Access) else {
        return Ok(None);
    };
    let asked = luminus_checker_asking::addresses::read(&mut check.asking(), address)?;
    let (live, _) = candidates(check, (&access, None))?;
    for held in live {
        let Some([_, theirs, _, _]) = check.typing().access_parts(held.type_)? else {
            continue;
        };
        let theirs = luminus_checker_asking::addresses::read(&mut check.asking(), theirs)?;
        let held = match crate::search::relation::relation(check, node, &asked, &theirs)? {
            Relation::Same => held,
            Relation::Inside(steps) => cut_down(check, node, held, &steps)?,
            Relation::Stopped(spent) => return Err(budget(check.checker, node, spent)),
            Relation::Equal
            | Relation::Covers
            | Relation::Apart
            | Relation::Overlap
            | Relation::Doubt(_)
            | Relation::Other => continue,
        };
        for (piece, piece_held) in crate::moves::mend::pieces::cut(check, node, &held)? {
            if let luminus_rules::Piece::Token { field: taken, .. } = piece
                && taken == field
            {
                return Ok(Some(piece_held));
            }
        }
        return Ok(None);
    }
    Ok(None)
}

/// The tokens in scope at an address, innermost first: those no use on
/// the path spent, and those spent. The one
/// reader of what is at an address by its root: the tokens of the roots
/// of its class (`request.rs`, `of_class`), each address read through
/// what its root is bound to and compared by the relation of two
/// addresses (`luminus_checker_asking`, `addresses.rs`), so a token kept under one name an
/// equation binds to an address is found under another bound to the
/// same. A token above is found only where `above` asks it. O(the
/// tokens of the class), each one relation.
// tidy(decides addresses_root): the key of the class of the tokens at an address, each then
// compared by the relation of two addresses
pub fn at_address(
    check: &mut Tokens<'_, '_>,
    node: Node,
    address: Value,
    above: bool,
) -> Stopping<(Vec<Held>, Vec<Held>)> {
    use crate::search::relation::Relation;
    let Some(root) =
        luminus_checker_asking::addresses::root(&mut check.asking().checker.rules, address)?
            .as_it_stands_or_fault()?
            .local()
    else {
        return Ok((Vec::new(), Vec::new()));
    };
    let tokens = of_class(
        &mut check.asking(),
        luminus_checker_asking::addresses::Root::Local(root),
    )?;
    let (live, spent) = sorted(check, tokens)?;
    let asked = luminus_checker_asking::addresses::read(&mut check.asking(), address)?;
    let placed = |check: &mut Tokens<'_, '_>, tokens: Vec<Held>| -> Stopping<Vec<Held>> {
        let mut found = Vec::new();
        for held in tokens {
            let Some(theirs) = address_of(&mut check.asking(), held.type_)? else {
                continue;
            };
            let theirs = luminus_checker_asking::addresses::read(&mut check.asking(), theirs)?;
            match crate::search::relation::relation(check, node, &asked, &theirs)? {
                Relation::Same => found.push(held),
                Relation::Inside(_) if above => found.push(held),
                Relation::Stopped(spent) => return Err(budget(check.checker, node, spent)),
                Relation::Equal
                | Relation::Inside(_)
                | Relation::Covers
                | Relation::Apart
                | Relation::Overlap
                | Relation::Doubt(_)
                | Relation::Other => {}
            }
        }
        Ok(found)
    };
    let live = placed(check, live)?;
    let spent = placed(check, spent.into_iter().map(|(held, _)| held).collect())?;
    Ok((live, spent))
}

/// The content the innermost access in scope at an address holds, a
/// local or a field of one, spent or not; none where none is.
pub fn held_at(check: &mut Tokens<'_, '_>, node: Node, address: Value) -> Stopping<Option<Value>> {
    let (live, spent) = at_address(check, node, address, false)?;
    for held in live.into_iter().chain(spent) {
        if let Some((_, content)) = access_parts(&mut check.checker.rules, held.type_)? {
            return Ok(Some(content));
        }
    }
    Ok(None)
}

/// The part of the access at `address`, or above it, that no use on the
/// path spent; none where no access is there.
pub fn access_part_at(
    check: &mut Tokens<'_, '_>,
    node: Node,
    address: Value,
) -> Stopping<Option<Value>> {
    let (live, _) = at_address(check, node, address, true)?;
    for held in live {
        if let Some([_, _, _, part]) = check.typing().access_parts(held.type_)? {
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
pub fn stated_constructor(
    check: &mut Tokens<'_, '_>,
    node: Node,
    of: Value,
    address: Value,
) -> Stopping<Option<luminus_rules::terms::ConstructorNumber>> {
    let (live, _) = at_address(check, node, address, false)?;
    for held in live {
        if let Some([_, _, content, _]) = check.typing().access_parts(held.type_)? {
            return luminus_checker_asking::heads::content_constructor(
                &mut check.asking(),
                of,
                content,
            );
        }
        if let Some([_, _, content, _, _, kept, _]) = check.typing().shell_parts(held.type_)? {
            return Ok(
                match luminus_checker_asking::heads::kept_constructor(&mut check.asking(), kept)? {
                    Some(kept) => Some(kept),
                    None => luminus_checker_asking::heads::content_constructor(
                        &mut check.asking(),
                        of,
                        content,
                    )?,
                },
            );
        }
    }
    Ok(None)
}

/// The type of an `Access` with its content `.Initialized(value)` in
/// place of the one it has, the content held of type `held`; none for
/// any other type.
pub fn access_holding(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    type_: Value,
    held: Value,
    value: Value,
) -> Stopping<Option<Value>> {
    if access_parts(&mut check.checker.rules, type_)?.is_none() {
        return Ok(None);
    }
    let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(arguments.count() as usize);
    for position in 0..arguments.count() {
        values.push(
            check
                .checker
                .rules
                .converting()
                .argument_at(arguments, position)?,
        );
    }
    let Some(content) = check.checker.members.offered(Role::Content) else {
        return Ok(None);
    };
    let Some(initialized) = content
        .constructors(&check.checker.members)
        .and_then(|constructors| {
            luminus_rules::enumerations::ContentForm::Initialized
                .number()
                .item(constructors)
        })
        .map(|constructor| constructor.member)
    else {
        return Ok(None);
    };
    let target = content.of_its_block(check.checker, initialized);
    values[2] = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[held, value],
    )?
    .0;
    // The type is an `Access`.
    let access = check.checker.members.proved(Role::Access, Role::Access)?;
    Ok(Some(luminus_checker_asking::library::applied(
        &mut check.asking(),
        access,
        &values,
    )?))
}

/// The address of an `Access`; none for any other type.
pub fn access_address(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    type_: Value,
) -> Stopping<Option<Value>> {
    Ok(access_parts(&mut check.rules, type_)?.map(|(at, _)| at))
}

/// The address and the content of an `Access`; none for any other type,
/// as the rules know it (`Check::access_parts`).
fn access_parts(
    rules: &mut luminus_rules::Check<'_>,
    type_: Value,
) -> Stopping<Option<(Value, Value)>> {
    Ok(rules
        .typing()
        .access_parts(type_)?
        .map(|[_, at, content, _]| (at, content)))
}
