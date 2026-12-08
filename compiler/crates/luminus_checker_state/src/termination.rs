//! How the definitions of a block end: which cycles of calls are whole,
//! and the list each definition goes down by
//! (`language/syntax.md`, Termination; `luminus_rules`,
//! `termination.rs`).
//!
//! **Closing.** The rules log each mention, in a declared type or a
//! body, of a definition of the block whose cycle is not whole: every
//! statement that writes a member walks its type and its value with the
//! member in work, so the member is reserved before its type is read.
//! When a statement gives a body, or a member written inside its value
//! ends before it (`luminus_rules`, `Check::member_ends`), the
//! definitions that are open, written and not whole, are looked at: the strongly connected parts of "the
//! type or the body of `a` mentions `b`" (Tarjan, "Depth-first search
//! and linear graph algorithms", 1972), each
//! after the parts it mentions. A part closes where every definition it
//! reaches has its body and closed; it then gets its lists, the builder
//! is told, and from the next statement on its definitions unfold. The
//! walk runs only where it can close something: over the new bodies
//! alone, or over every open definition where one of the new bodies is
//! one an open definition was waiting for.
//!
//! **The lists** of one part are found a column at a time. A column
//! gives each definition one of its parameters, such that every call
//! passes, at the callee's parameter, the caller's parameter itself or a
//! piece of it, and one call at least a piece. An argument comes from
//! one parameter at most, so the parameter of one definition fixes that
//! of each definition that calls it: the columns are those of one
//! definition's parameters, each followed back along the calls. The
//! calls that pass a piece are done; what is left is split again into
//! its strongly connected parts, a rank tells the parts apart, in the
//! order that makes each call between two of them go down, and each part
//! that still calls itself is given its next column. Any column that
//! fits may be taken first, since taking it only removes calls
//! (Bulwahn, Krauss and Nipkow, "Finding lexicographic orders for
//! termination proofs in Isabelle/HOL", 2007), so lists are found
//! wherever lists exist, and no order of the parameters is tried.
//!
//! **What may not end.** Where each definition holds what may not end is
//! what its body logged. What it held of a member of its own part is
//! answered when the part closes, as a least fixed point, each place added
//! once (`holds_of_part`): LUS5003 where code had to end. Where no list of
//! a part goes down, it is walked again with a fuel (`luminus_checker`, `walked_again.rs`,
//! `again_part`), and closes then as the definitions with a fuel and
//! the definitions calling them; where it cannot be, a part whose types
//! name it or whose functions no statement wrote, LUS5001.
//!
//! Time: to close, O(the open definitions and their mentions) for each
//! body an open definition waited for, and O(its mentions) for any
//! other. To find the lists of a part of C calls whose definitions have
//! at most P parameters, O(P · C) for a column and at most P + 1
//! columns. Space: the mentions of the open definitions.

use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_rules::HoldsTyping;
use luminus_rules::terms::{Declaration, Holds, Measure, Member, Read as _, Target};
use luminus_rules::{Below, Candidates, CycleMention, HeldWhere, HoldsQuestion, Passed};
use luminus_structures::{Map, Set, strongly_connected};

use crate::checker::{Answered as _, Checker};
use luminus_names::names::Place;
use luminus_names::role_table::Role;

type Mention = CycleMention;

/// The cycles of calls of the block in work.
#[derive(Default)]
pub struct Cycles {
    /// The definitions that have their bodies and are not whole, in the
    /// order written.
    open: Vec<Member>,
    /// The mentions each open definition makes of definitions that were
    /// not whole.
    // tidy(table): no answer: the mentions each open definition made of definitions not whole,
    // recorded as it was walked
    mentions: Map<Member, Vec<Mention>>,
    /// The members with no body yet that an open definition mentions.
    // tidy(table): no answer: the members with no body yet that an open definition mentions
    awaited: Set<Member>,
    /// Where the bodies of the open definitions hold what may not end
    /// (`language/syntax.md`, Termination, In a record), by definition.
    // tidy(table): no answer: what the body of each open definition holds that may not end,
    // recorded as it was walked
    not_ending: Map<Member, Vec<Holds>>,
    /// What those bodies held of definitions whose places were not
    /// stated yet, by the definition that held it.
    // tidy(table): no answer: what the body of each open definition held of definitions whose
    // places were not stated yet
    asked: Map<Member, Vec<HoldsQuestion>>,
    /// The function each definition is, where its statement wrote one
    /// with its body: what a second walk reads (`luminus_checker`, `measure.rs`, `again`).
    // tidy(table): no answer: the function each definition's statement wrote, which a second walk
    // reads
    sources: Map<Member, Source>,
    /// The parts whose calls go down by no list, each owed a second
    /// walk, in the order found.
    again: Vec<Vec<Member>>,
    /// While a cycle is walked again, each of its definitions with the
    /// definition with a fuel that its name stands for there.
    renamed: Vec<(Member, Member)>,
}

/// The one method that changes each thing the cycles hold, for the
/// walk.
impl Cycles {
    /// What the end of a statement found of the judgments its members
    /// hold where they call one another.
    pub fn holds_found(&mut self, not_ending: Vec<(Member, Holds)>, asked: Vec<HoldsQuestion>) {
        for (member, place) in not_ending {
            self.not_ending.entry(member).or_default().push(place);
        }
        for ask in asked {
            self.asked.entry(ask.member).or_default().push(ask);
        }
    }

    /// Keeps the source of a definition, to walk it again with a fuel.
    pub fn keep_source(&mut self, member: Member, source: Source) {
        self.sources.insert(member, source);
    }

    /// The source of a definition, now walked again; none where none was
    /// kept.
    pub fn walk_source_again(&mut self, member: Member) -> Option<Source> {
        let source = self.sources.get_mut(&member)?;
        source.walked = true;
        Some(*source)
    }

    /// The first cycle to walk again with a fuel, taken off.
    pub fn take_again(&mut self) -> Option<Vec<Member>> {
        (!self.again.is_empty()).then(|| self.again.remove(0))
    }

    /// A member of a cycle walked again is `fueled` there.
    pub fn renamed(&mut self, member: Member, fueled: Member) {
        self.renamed.push((member, fueled));
    }

    /// No member of a cycle is walked again under another name.
    pub fn clear_renamed(&mut self) {
        self.renamed.clear();
    }

    /// The member of a cycle walked again that `member` stands for
    /// there, the member itself where none is walked again.
    pub(crate) fn fueled(&self, member: Member) -> Member {
        self.renamed
            .iter()
            .find(|(of, _)| *of == member)
            .map_or(member, |(_, fueled)| *fueled)
    }
}

/// Takes in the bodies a statement gave, with the mentions the rules
/// logged for them, and closes each cycle that is whole now.
pub fn bodies_written(check: &mut Checker<'_>, bodies: &[Member], mentions: Vec<Mention>) {
    let mut waited_for = false;
    // A cell of static memory has no body that unfolds, and is in no
    // cycle.
    let bodies: Vec<Member> = bodies
        .iter()
        .copied()
        .filter(|&member| {
            !check
                .rules
                .writer()
                .declaration(member)
                .and_then(Declaration::static_cell)
                .is_some()
        })
        .collect();
    let bodies = &bodies[..];
    for &member in bodies {
        waited_for |= check.cycles.awaited.remove(&member);
        check.cycles.open.push(member);
    }
    for mention in mentions {
        if !bodies.contains(&mention.callee)
            && check
                .rules
                .writer()
                .declaration(mention.callee)
                .and_then(Declaration::declared)
                .is_some()
        {
            check.cycles.awaited.insert(mention.callee);
        }
        check
            .cycles
            .mentions
            .entry(mention.caller)
            .or_default()
            .push(mention);
    }
    if waited_for {
        let open = check.cycles.open.clone();
        close(check, &open);
    } else {
        close(check, bodies);
    }
}

/// Closes what is left when the block ends: a member that never got its
/// body is assumed by then, and holds no one back.
pub fn block_ends(check: &mut Checker<'_>) {
    let open = check.cycles.open.clone();
    close(check, &open);
}

/// Closes each strongly connected part of the candidates that reaches
/// only definitions that are whole or close with it.
fn close(check: &mut Checker<'_>, candidates: &[Member]) {
    if candidates.is_empty() {
        return;
    }
    let index: Map<Member, usize> = candidates
        .iter()
        .enumerate()
        .map(|(at, member)| (*member, at))
        .collect();
    // The candidates each candidate mentions, and whether it mentions a
    // definition that cannot close now.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); candidates.len()];
    let mut held: Vec<bool> = vec![false; candidates.len()];
    for (at, member) in candidates.iter().enumerate() {
        for mention in check.cycles.mentions.get(member).map_or(&[][..], |all| all) {
            if let Some(&to) = index.get(&mention.callee) {
                edges[at].push(to);
                continue;
            }
            held[at] |= match check.rules.writer().declaration(mention.callee) {
                // Whole where the block states how it ends.
                Some(Declaration::Definition { .. }) => {
                    check.rules.writer().termination(mention.callee).is_none()
                }
                Some(Declaration::Declared { .. }) => true,
                _ => false,
            };
        }
    }
    let parts = strongly_connected(&edges);
    let mut part_of = vec![0; candidates.len()];
    for (number, part) in parts.iter().enumerate() {
        for &at in part {
            part_of[at] = number;
        }
    }
    let mut closed = vec![false; parts.len()];
    for (number, part) in parts.iter().enumerate() {
        let stands = part.iter().all(|&at| {
            !held[at]
                && edges[at]
                    .iter()
                    .all(|&to| part_of[to] == number || closed[part_of[to]])
        });
        if !stands {
            continue;
        }
        closed[number] = true;
        let members: Vec<Member> = part.iter().map(|&at| candidates[at]).collect();
        close_part(check, &members);
    }
}

/// Finds the lists of one part that is whole, and tells the builder; or
/// says which call is not seen to go down, and leaves the definitions
/// assumed at their types, so that nothing unfolds what may not end.
fn close_part(check: &mut Checker<'_>, members: &[Member]) {
    let (holds, ends) = holds_of_part(check, members);
    let index: Map<Member, usize> = members
        .iter()
        .enumerate()
        .map(|(at, member)| (*member, at))
        .collect();
    let mut calls = Vec::new();
    let mut failed = false;
    let mut instances = luminus_rules::Cycles::default();
    for (at, member) in members.iter().enumerate() {
        for mention in check.cycles.mentions.remove(member).unwrap_or_default() {
            let Some(&to) = index.get(&mention.callee) else {
                continue;
            };
            let place =
                Place::of_spot(mention.place).unwrap_or(check.members.places()[member.index()]);
            for handed in &mention.handed {
                instances.hands(
                    (mention.caller, handed.from),
                    (mention.callee, handed.to),
                    handed.grows,
                    place,
                );
            }
            match mention.call {
                Some(passed) => calls.push(Call {
                    caller: at,
                    callee: to,
                    passed,
                    place,
                }),
                None => {
                    failed = true;
                    check.said.say(Diagnostic::new(
                        Code::RecursionNotStructural,
                        place,
                        Message::new(
                            "a definition is mentioned inside its own cycle of calls and is \
                             not called: its name is no value there",
                        ),
                    ));
                }
            }
        }
    }
    // An instance binder that grows around the cycle makes copies
    // without end (`language/values.md`, Keys): the rules refuse the
    // block where it ends (`luminus_rules`, `ends.rs`, `InstanceGrows`),
    // and how the part ends is not asked.
    let grows = !instances.growing().is_empty();
    // In the order of the source: the call blamed is the first.
    calls.sort_by_key(|call| call.place.statement());
    let lists = if failed {
        None
    } else if grows {
        lists(members.len(), &calls).answer()
    } else {
        match lists(members.len(), &calls) {
            Ok(lists) => Some(lists),
            // A part is walked again with a fuel (`luminus_checker`, `measure.rs`), once and
            // where the statements wrote its functions. It stays open and
            // unfolds nowhere meanwhile.
            Err(Unordered { .. }) if walks_again(check, members) => {
                check.cycles.again.push(members.to_vec());
                check.cycles.open.retain(|member| !members.contains(member));
                return;
            }
            // One a fuel would end where the run gives none needs the
            // fuel, a role no declaration plays: LUS1004 (`language/library.md`,
            // Roles).
            Err(Unordered(left)) if written_once(check, members) => {
                let place = not_smaller(&calls, &left).place;
                match check.needed_by_proof(Role::EveryNaturalIsAccessible) {
                    Ok(_) => check.said.say(not_smaller(&calls, &left)),
                    Err(not_played) => check.said.say(
                        Diagnostic::new(
                            crate::roles::NotPlayed::CODE,
                            place,
                            not_played.message("the measure of a cycle of calls"),
                        )
                        .found_by(crate::roles::NotPlayed::SECTION),
                    ),
                }
                None
            }
            Err(Unordered(left)) => {
                check.said.say(not_smaller(&calls, &left));
                None
            }
        }
    };
    check
        .cycles
        .open
        .retain(|member| !index.contains_key(member));
    match lists {
        Some(lists) => {
            let cycle: Vec<luminus_rules::terms::Ending<'_>> = members
                .iter()
                .zip(&lists)
                .zip(holds)
                .map(|((member, list), holds)| (*member, &list[..], holds))
                .collect();
            check.rules.close_cycle(&cycle);
            for place in ends {
                check.said.say(Diagnostic::new(
                    Code::MayNotEndInErasedPosition,
                    place,
                    Message::new(
                        "this may not end: an `unbounded` loop, or a definition that holds one, stands where nothing runs or in a tracked function",
                    ),
                )
                .found_by("syntax.md#termination"));
            }
        }
        None => {
            for &member in members {
                match check.rules.failed(member) {
                    // A definition of a cycle that does not end keeps the
                    // type its name was bound to when its statement ended.
                    luminus_rules::FailedMember::KeepsItsType
                    | luminus_rules::FailedMember::HasNoType => {}
                }
            }
        }
    }
}

/// A call inside one part: the caller and the callee by their place in
/// the part, and what each argument is of the caller's parameters.
struct Call {
    caller: usize,
    callee: usize,
    passed: Box<[Passed]>,
    place: Place,
}

/// The error for the calls of a part that no column orders: at the first
/// that passes no piece, or at the first.
fn not_smaller(calls: &[Call], left: &[usize]) -> Diagnostic<Place> {
    let passes_piece = |call: &Call| {
        call.passed
            .iter()
            .any(|passed| matches!(passed, Passed::Piece(_)))
    };
    let blamed = left
        .iter()
        .map(|&at| &calls[at])
        .find(|call| !passes_piece(call))
        .unwrap_or(&calls[left[0]]);
    let message = if passes_piece(blamed) {
        Message::new(
            "the {calls} calls of this cycle go down by no order of the parameters: each \
             parameter that one call passes a piece of is passed something else by another. \
             Pass a `fuel` and call with a piece of it",
        )
    } else {
        Message::new(
            "this call is not seen to be smaller, among {calls} of its cycle: no argument is \
             a piece of a parameter, which is a field a pattern took out of it, a projection \
             of it, or such a piece applied. Pass a `fuel` and call with a piece of it",
        )
    };
    Diagnostic::new(
        Code::RecursionNotStructural,
        blamed.place,
        message.with("calls", Named::Count(left.len() as u64)),
    )
}

/// The list of each of `count` definitions that every call goes down
/// by; or the calls of a part that no column orders.
/// The positions of the binders of a join point that each call of it
/// in its function goes down by, from what each argument of each call
/// is (`luminus_rules`, `join.rs`); none where no list orders them. A
/// call that waits goes down by none (`luminus_rules::waits`), nor does a
/// turn of a server loop (`luminus_rules::progresses`). One function's lists, as
/// `lists` finds them.
pub fn join_order(calls: &[Box<[Passed]>], place: Place) -> Option<Vec<u32>> {
    let calls: Vec<Call> = calls
        .iter()
        .filter(|passed| !luminus_rules::waits(passed) && !luminus_rules::progresses(passed))
        .map(|passed| Call {
            caller: 0,
            callee: 0,
            passed: passed.clone(),
            place,
        })
        .collect();
    let lists = lists(1, &calls).answer()?;
    Some(
        lists[0]
            .iter()
            .filter_map(|measure| match *measure {
                Measure::Parameter(position) => Some(position),
                Measure::Rank(_) => None,
            })
            .collect(),
    )
}

/// The calls no column of a measure goes down on, where the lists stop.
struct Unordered(Vec<usize>);

impl crate::checker::NeverWaits for Unordered {}

// tidy(ends): each part splits into smaller parts of the calls
fn lists(count: usize, calls: &[Call]) -> Result<Vec<Vec<Measure>>, Unordered> {
    let mut lists = vec![Vec::new(); count];
    // The parts still to order: their definitions and their calls.
    let mut work: Vec<(Vec<usize>, Vec<usize>)> =
        vec![((0..count).collect(), (0..calls.len()).collect())];
    let mut column: Vec<Option<u32>> = vec![None; count];
    while let Some((part, inside)) = work.pop() {
        if inside.is_empty() {
            continue;
        }
        if !fits_a_column(&part, &inside, calls, &mut column) {
            return Err(Unordered(inside));
        }
        for &at in &part {
            lists[at].push(Measure::Parameter(column[at].unwrap_or(0)));
        }
        // The calls that pass the parameter itself are left.
        let left: Vec<usize> = inside
            .into_iter()
            .filter(|&at| {
                let call = &calls[at];
                let given = column[call.callee].unwrap_or(0) as usize;
                !matches!(call.passed.get(given), Some(Passed::Piece(_)))
            })
            .collect();
        if left.is_empty() {
            continue;
        }
        let place: Map<usize, usize> = part.iter().enumerate().map(|(at, of)| (*of, at)).collect();
        let mut edges = vec![Vec::new(); part.len()];
        for &at in &left {
            edges[place[&calls[at].caller]].push(place[&calls[at].callee]);
        }
        let parts = strongly_connected(&edges);
        let mut rank = vec![0; part.len()];
        for (number, inner) in parts.iter().enumerate() {
            for &at in inner {
                rank[at] = number;
                lists[part[at]].push(Measure::Rank(number as u32));
            }
        }
        let mut calls_of: Vec<Vec<usize>> = vec![Vec::new(); parts.len()];
        for at in left {
            let (from, to) = (
                rank[place[&calls[at].caller]],
                rank[place[&calls[at].callee]],
            );
            if from == to {
                calls_of[from].push(at);
            }
        }
        for (inner, inside) in parts.into_iter().zip(calls_of) {
            work.push((inner.into_iter().map(|at| part[at]).collect(), inside));
        }
    }
    Ok(lists)
}

/// Finds a parameter of each definition of a strongly connected part
/// such that every call passes that of its caller, or a piece of it, at
/// that of its callee, and one call a piece. It is left in `column`.
/// O(the parameters of one definition · the calls).
// tidy(ends): each definition once, by `column`
fn fits_a_column(
    part: &[usize],
    inside: &[usize],
    calls: &[Call],
    column: &mut [Option<u32>],
) -> bool {
    let mut into: Map<usize, Vec<usize>> = Map::default();
    for &at in inside {
        into.entry(calls[at].callee).or_default().push(at);
    }
    // The definition with the fewest parameters is the one tried.
    let Some((&first, arity)) = into
        .iter()
        .map(|(callee, calls_in)| (callee, calls[calls_in[0]].passed.len()))
        .min_by_key(|&(callee, arity)| (arity, *callee))
    else {
        return false;
    };
    'parameter: for parameter in 0..arity as u32 {
        for &at in part {
            column[at] = None;
        }
        column[first] = Some(parameter);
        let mut reached = vec![first];
        let mut piece = false;
        while let Some(callee) = reached.pop() {
            let given = column[callee].unwrap_or(0) as usize;
            for &at in into.get(&callee).map_or(&[][..], |all| all) {
                let call = &calls[at];
                let own = match call.passed.get(given) {
                    Some(Passed::Same(own)) => *own,
                    Some(Passed::Piece(own)) => {
                        piece = true;
                        *own
                    }
                    _ => continue 'parameter,
                };
                match column[call.caller] {
                    None => {
                        column[call.caller] = Some(own);
                        reached.push(call.caller);
                    }
                    Some(chosen) if chosen == own => {}
                    Some(_) => continue 'parameter,
                }
            }
        }
        if piece {
            return true;
        }
    }
    false
}

/// Where each member of a part that closes holds what may not end, and
/// the places where code has to end that held what one of them holds.
/// What a body held of a member of the part is a place through it where
/// it is the whole value of that member, and otherwise asks what the
/// part holds: so the places grow, from what the bodies logged, until
/// they stand (a least fixed point, each place added once). A member of
/// another part that never closed holds nothing. O(rounds × asked ×
/// the places read).
fn holds_of_part(check: &mut Checker<'_>, members: &[Member]) -> (Vec<Box<[Holds]>>, Vec<Place>) {
    let mut candidates = Candidates::default();
    let mut asked = Vec::new();
    for member in members {
        let held = check.cycles.not_ending.remove(member).unwrap_or_default();
        candidates.insert(*member, held);
        asked.extend(check.cycles.asked.remove(member).unwrap_or_default());
    }
    loop {
        let mut grew = false;
        for ask in &asked {
            let place = match &ask.at {
                HeldWhere::Ends | HeldWhere::Called { ends: true } => continue,
                HeldWhere::Called { ends: false } => {
                    if check.typing().holds_below(ask.of, &ask.path, &candidates) != Below::Whole {
                        continue;
                    }
                    Holds {
                        at: Box::default(),
                        through: None,
                    }
                }
                HeldWhere::Held(at)
                    if ask.applied && ask.path.is_empty() && members.contains(&ask.of) =>
                {
                    if check.typing().holds_below(ask.of, &[], &candidates) == Below::Nothing {
                        continue;
                    }
                    Holds {
                        at: at.clone().into_boxed_slice(),
                        through: Some((Target::Own(ask.of), Box::default())),
                    }
                }
                at @ (HeldWhere::Held(_) | HeldWhere::Runs) => {
                    if check.typing().holds_below(ask.of, &ask.path, &candidates) == Below::Nothing
                    {
                        continue;
                    }
                    Holds {
                        at: match at {
                            HeldWhere::Held(at) => at.clone().into_boxed_slice(),
                            HeldWhere::Runs | HeldWhere::Ends | HeldWhere::Called { .. } => {
                                Box::default()
                            }
                        },
                        through: None,
                    }
                }
            };
            let held = candidates.entry(ask.member).or_default();
            if !held.contains(&place) {
                held.push(place);
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    let ends = asked
        .iter()
        .filter(|ask| match ask.at {
            HeldWhere::Ends => {
                check.typing().holds_below(ask.of, &ask.path, &candidates) != Below::Nothing
            }
            HeldWhere::Called { ends: true } => {
                check.typing().holds_below(ask.of, &ask.path, &candidates) == Below::Whole
            }
            HeldWhere::Held(_) | HeldWhere::Runs | HeldWhere::Called { .. } => false,
        })
        .filter_map(|ask| Place::of_spot(ask.place))
        .collect();
    let holds = members
        .iter()
        .map(|member| minimal(candidates.remove(member).unwrap_or_default()))
        .collect();
    (holds, ends)
}

/// The places with none that another covers: a place below one that
/// holds everything there adds nothing.
fn minimal(mut places: Vec<Holds>) -> Box<[Holds]> {
    places.sort_by_key(|place| place.at.len());
    let mut kept: Vec<Holds> = Vec::with_capacity(places.len());
    for place in places {
        let covered = kept.iter().any(|other| {
            place.at.starts_with(&other.at)
                && (other.through.is_none()
                    || (other.at == place.at && other.through == place.through))
        });
        if !covered {
            kept.push(place);
        }
    }
    kept.into_boxed_slice()
}

/// Whether a part whose calls go down by no list is walked again with a
/// fuel: it is written once (`written_once`), and the library gives a
/// fuel.
fn walks_again(check: &mut Checker<'_>, members: &[Member]) -> bool {
    written_once(check, members)
        && check
            .members
            .offered(Role::EveryNaturalIsAccessible)
            .is_some()
}

/// Whether each definition of a part was written by its statement as a
/// function and was not walked again, its type naming none of the part:
/// a fuel would end it.
fn written_once(check: &mut Checker<'_>, members: &[Member]) -> bool {
    members.iter().all(|member| {
        check
            .cycles
            .sources
            .get(member)
            .is_some_and(|source| !source.walked)
            && !type_names_any(check.rules.writer(), *member, members)
    })
}

/// Whether the declared type of a definition names one of `members`,
/// through the solutions of the unknowns it holds: a type is no body,
/// and a name of the cycle there is not walked again, so such a cycle
/// goes down by its lists or not at all. O(the nodes of the type).
// tidy(ends): a term and the solutions of its unknowns, none of which names itself
fn type_names_any(writer: &luminus_rules::Writer<'_>, member: Member, members: &[Member]) -> bool {
    use luminus_rules::terms::{Declaration, Form, Read, Target};
    let type_ = match writer.declaration(member) {
        Some(Declaration::Definition { type_, .. } | Declaration::Declared { type_ }) => type_,
        Some(
            Declaration::External { .. }
            | Declaration::StaticCell { .. }
            | Declaration::Former { .. }
            | Declaration::Constructor { .. },
        )
        | None => return false,
    };
    let mut work = vec![type_];
    while let Some(term) = work.pop() {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other form is walked through its parts, which `parts` names for each"
        )]
        match writer.form(term) {
            Form::Mention(Target::Own(named), _) if members.contains(&named) => return true,
            Form::Unknown { unknown, .. } => work.extend(writer.solution(unknown)),
            form => form.parts(|branch| writer.branch_form(branch), &mut |part, _| {
                work.push(part)
            }),
        }
    }
    false
}

/// The function a definition is, as its statement wrote it with its
/// body: the statement and the value of the definition.
#[derive(Clone, Copy)]
pub struct Source {
    pub statement: u32,
    pub value: luminus_abstract_syntax::Node,
    /// Whether it was walked again already.
    pub walked: bool,
}
