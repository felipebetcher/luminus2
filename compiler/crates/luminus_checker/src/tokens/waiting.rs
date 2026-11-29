//! A request the deciders cannot answer yet waits (`language/tokens.md`,
//! A request that waits).
//!
//! **Where it waits.** A request whose token is chosen, but whose part
//! the deciders cannot compare with the part asked, the same or below,
//! because a hypothesis they read waits on an unknown (`moves.rs`,
//! `part_compared`), is deferred: nothing is written, since which move
//! answers it, the cast or the split, is what the comparison decides.
//!
//! **What it reserves.** The search of the call gives it a statement
//! reserved in front of the call's statement (`in_front::reserved`,
//! `Check::reserve`), of the tuple type of two unknown types, the token
//! asked and the tokens the moves leave, and the binder of the call is
//! the first field of that name: the call is written whole now, and
//! nothing after it waits on its token. The part of the statement is
//! kept as a step of the walk on the unknown the comparison waited on
//! (`TokensStep::Moves`), taken up at its mark when that unknown is
//! solved: a block of its own (`in_front::body`), whose statements are the
//! moves, written from where the search stopped, and whose value is the
//! token and the tokens the moves left. So the moves stand in the term
//! where the request stood, and the replay counts them there, before
//! every statement that came after it, whenever they were written.
//!
//! **What a later request sees.** The deferred request claims its token
//! (`Claim`, which this layer keeps, in the order claimed, and an attempt
//! given up drops): no candidate list holds a claimed token
//! (`request.rs`, `sorted`). A request left to the end of its statement
//! whose type is not known yet, as `state: A.State(instance)` before the
//! default of `A`, claims what its type may come to (`claimed_by_type`).
//! A later request that a claim could answer, at an address not proved
//! apart, reads what that one takes where it stands, so it presses the
//! claim (`press`): the comparisons it waits on are asked at last, as the
//! end of the definition asks them, and the defaults it waits on given, as
//! where its statement ends. Only where the claim still holds does the
//! later request wait on it, reserving its moves the same way and claiming
//! the same token after it. So requests at one token are answered in the
//! order of the source whatever order their waits are woken in. A claim
//! counts where its mark stands on the path to where the search stands, as
//! a use does (`index.rs`, `on_the_path`), so one in another branch of a
//! `match` binds nothing; it ends when the request is answered. A request
//! that still waits where its moves are taken up reserves them again
//! inside the block, whose value hands out that reservation's fields.
//!
//! **Where paths meet** what a path leaves is read where it stands (an end
//! of a `match`, `walk/meetings.rs`, `met`; a call of a loop, `walk/loop_heads.rs`,
//! `path`), and the rest of the block is read under it, while the second
//! name of a reservation has no type until its moves are written. So the
//! claims of moves reserved on the path are pressed there first
//! (`pressed`); one that still holds is LUS2002 for what it waits on,
//! where that was left out, the error the end of the definition would
//! give. The comparison of what the paths leave then has no case of its
//! own.
//!
//! **Where it comes from.** Lean 4 keeps an instance problem that fails
//! as a synthetic metavariable and retries it only once a metavariable
//! its goal read is assigned (`Stopping/SyntheticMVars.lean`,
//! `isStuckTCUnchanged`), and Agda keeps `FindInstance` as a constraint
//! with a blocker woken by the assignment (`Constraints.hs`,
//! `wakeupConstraints`): here the step hangs on the list of the unknown
//! (`state/unknowns.rs`). Their pending problem writes nothing until it is
//! solved; a request's moves are statements that must stand before the
//! later ones, so it reserves them. VeriFast takes a chunk whole where the
//! fraction asked is equal, splits it where `0 < t < coef`, and fails
//! otherwise, asked of the prover at once (`assertions.ml`, `match_coef`),
//! as Viper's Silicon asserts the shortfall of `PermMinus` at once
//! (`ChunkSupporter.scala`): their prover holds every fact when it is
//! asked, where a fact here may read an unknown of the checker not solved
//! yet. A part is positive, so the rest of a split is no zero part, and
//! the choice of the move waits with the comparison.
//!
//! A point that must have the answer presses it: Lean runs the default
//! instances and reports what is still stuck where it synthesizes with
//! `postpone := .no` (`synthesizeSyntheticMVars`), and GHC defaults its
//! wanted constraints at the end of a binding group. Here a later request
//! that reads what the waiting one takes, and a reading of what a path
//! leaves, press it by the last step of unification and the defaults,
//! which a binding by a pattern already presses (`tokens/stages.rs`,
//! `pattern_asks`). None of those postpones what takes a linear resource:
//! a resource-managing search threads what is left as an input and an
//! output of each goal (Hodas, Cervesato and Pfenning, the IO system of
//! Lolli), as the index does for a path, and a postponed request keeps
//! the threading whole only by holding its output place, the statement
//! reserved, and its input, the claim, from the start.
//!
//! **A request never answered.** The unknown it waited on is never
//! solved, and the end of the definition says "cannot infer" (LUS2002)
//! for the oldest unknown left, where it was made: what to write. Where
//! the unknown is solved and the part asked is then short, LUS4019 stands
//! at the call, where the step is taken up.
//!
//! Time: a deferral is the tuple type of two unknowns, one statement
//! reserved and one claim; a request asks the claims open, O(the
//! requests waiting), each a comparison of two addresses; a press asks
//! the comparisons that wait on what the claims wait on, each once; the moves
//! taken up cost what they would have cost at once, and the tuple of the
//! tokens left, O(the tokens of the scope). Space: a claim and a step for
//! each request waiting.

use super::*;
use crate::state::checker::Stopping;
use crate::state::unknowns::{Waiting, Waits};
use crate::tokens::in_front::Reservation;
use crate::tokens::layer::Tokens;
use luminus_names::names::At;
use luminus_rules::terms::{Read as _, Unknown};
use luminus_rules::{Expected, Typed};

/// A request whose moves wait, as `TokensStep::Moves` keeps it: its call, its
/// type, the tuple type of the statement reserved for its moves, and the
/// token it takes of where the search chose one.
pub(crate) struct Moves {
    node: Node,
    type_: Value,
    expected: Expected,
    from: Option<Held>,
}

impl Moves {
    /// The tuple type of the statement reserved for the moves.
    pub(crate) fn expected(&self) -> Expected {
        self.expected
    }

    /// The call whose request they answer.
    pub(crate) fn node(&self) -> Node {
        self.node
    }
}

/// A request deferred, or blocked by a claim, at a call: the statement
/// reserved in front for its moves, its step kept on `on`, and its token
/// claimed. LUS2002 where no statement stands to reserve moves in.
pub(super) fn deferred(
    check: &mut Tokens<'_>,
    node: Node,
    type_: Value,
    from: Option<Held>,
    on: Unknown,
) -> Stopping<Answer> {
    let at = at_node(node);
    // What it claims: the token it chose; or, blocked, the token the
    // claim before it holds, after it; or, where that claim holds none,
    // what its own type may come to.
    let token = match &from {
        Some(held) => Some(held.clone()),
        None => match read(check, type_)? {
            Some(asked) => match blocking(check, node, &asked)? {
                Some((_, held)) => held,
                None => return Err(luminus_rules::Wrong::Malformed.into()),
            },
            None => return Err(luminus_rules::Wrong::Malformed.into()),
        },
    };
    let claimed_type = token.as_ref().map_or(type_, |held| held.type_);
    if !crate::tokens::waiting::may_reserve(check) {
        return Err(crate::asking::unify::waits_not_yet(check, on, at));
    }
    let expected = moved_type(check, at)?;
    let moves = Moves {
        node,
        type_,
        expected,
        from,
    };
    let Some(crate::tokens::waiting::MovesKept {
        names: [token_name, rest],
        until,
        mark,
    }) = crate::tokens::waiting::keep_moves(check, moves, on, at)?
    else {
        return Err(crate::asking::unify::waits_not_yet(check, on, at));
    };
    check.claim(Claim {
        token,
        type_: claimed_type,
        at: mark,
        until,
        on,
        reserved: true,
    });
    Ok(Answer::Moved(token_name, rest))
}

/// The tuple type of a statement reserved for moves: two unknown types,
/// the token asked and the tuple of the tokens the moves leave, each of
/// the scope outside the tuple type, so the second does not read the
/// first field, which the token may fill with a field of a name, no
/// variable to solve over.
fn moved_type(check: &mut Tokens<'_>, at: luminus_names::names::At) -> Stopping<Expected> {
    let mut types = Vec::with_capacity(2);
    for _ in 0..2 {
        let typed = crate::tokens::checked::unknown_type(check, at)?;
        types.push(check.value(&typed)?);
        check.given_up(typed);
    }
    tuple_type_of(check, &types)
}

/// The token for the binder of a request whose moves wait: the name of
/// the first field of the statement reserved for them, at the type of
/// the binder.
pub(crate) fn moved_token(
    check: &mut Tokens<'_>,
    node: Node,
    token: Local,
    expected: Expected,
) -> Stopping<Typed> {
    let token = check.variable(Fresh::NEW, token)?;
    crate::tokens::checked::checked(check, node, token, expected)
}

/// The moves of a request taken up where they stand, once what it waited
/// on is solved: a block whose statements are the moves and whose value
/// is the token asked and the tuple of the tokens the moves left, against
/// the tuple type of the statement reserved for them.
pub(crate) fn moves_written(check: &mut Tokens<'_>, moves: Moves) -> Stopping<Typed> {
    let Moves {
        node,
        type_,
        expected,
        from,
    } = moves;
    // The request at the type of its binder, as the call asked it again
    // after the search: what the binders given last left open is open in
    // it. Where the call has not asked it yet, its type at the search,
    // whose binders given last still stand for themselves.
    let type_ = match asked_at_binder(check, expected)? {
        Some(asked) => asked,
        None => type_,
    };
    crate::tokens::in_front::body(check, (expected, None), |check| {
        let depth = check.state.scope().len();
        let answer = match from {
            Some(held) => from_token(check, node, type_, held)?,
            None => answered(check, node, type_, &[])?,
        };
        // The token, and where the moves wait again, the tokens they
        // will leave: the names of the statement reserved inside.
        let (token, further) = match answer {
            Answer::Held(held) => (held, None),
            Answer::Moved(token, rest) => {
                (held_local(check, token)?, Some(held_local(check, rest)?))
            }
            Answer::Fact(_) | Answer::Waits | Answer::Built | Answer::Refuted(_) => {
                return Err(luminus_rules::Wrong::Malformed.into());
            }
        };
        let mut left: Vec<Held> = crate::asking::unify::live_held(check)?
            .into_iter()
            .filter(|(position, held)| *position >= depth && !same_token(held, &token))
            .map(|(_, held)| held)
            .collect();
        left.extend(further);
        let mut types = Vec::with_capacity(left.len());
        for held in &left {
            types.push(held.type_);
        }
        let rest = tuple_type_of(check, &types)?;
        let mut fields = [Some(token), None];
        crate::tokens::checked::tupled(check, expected, 2, |check, parameter| {
            match fields[parameter.position].take() {
                Some(token) => {
                    let part = token_walked(check, &token)?;
                    crate::tokens::checked::checked(check, node, part, parameter.expected)
                }
                None => {
                    let mut tokens = left.iter();
                    let tuple =
                        crate::tokens::checked::tupled(check, rest, left.len(), |check, field| {
                            let held = tokens.next().ok_or(luminus_rules::Wrong::Malformed)?;
                            let part = token_walked(check, held)?;
                            crate::tokens::checked::checked(check, node, part, field.expected)
                        })?;
                    crate::tokens::checked::checked(check, node, tuple, parameter.expected)
                }
            }
        })
    })
}

/// The first field of the tuple type of the statement reserved for
/// moves, where it is known: the type of the binder of the request.
fn asked_at_binder(check: &mut Tokens<'_>, expected: Expected) -> Stopping<Option<Value>> {
    let weak = check.weak_head(expected.type_())?;
    let telescope = check.open(weak)?;
    let first = check.parameter(&telescope)?;
    Ok(check.waits_on(first)?.is_none().then_some(first))
}

/// What a deferred request takes of its token once its part compares:
/// the moves `part_taken` writes, then what it takes of the content; or,
/// where the comparison waits again, its moves reserved again here.
fn from_token(check: &mut Tokens<'_>, node: Node, type_: Value, held: Held) -> Stopping<Answer> {
    let asked = read(check, type_)?.ok_or(luminus_rules::Wrong::Malformed)?;
    let position = asked.roles.part.ok_or(luminus_rules::Wrong::Malformed)?;
    let address = asked.roles.address.map(|at| asked.arguments[at]);
    let held = match part_taken(check, node, &asked, address, held, position, true)? {
        Taken::Held(held) => held,
        Taken::Waits { held, on } => return deferred(check, node, type_, Some(held), on),
    };
    Ok(Answer::Held(
        match (asked.roles.address, asked.roles.content) {
            (Some(_), Some(content)) => {
                content_taken(check, node, &asked, held, content, (true, false))?
            }
            _ => held,
        },
    ))
}

/// The tuple type of these types, its binders unnamed.
fn tuple_type_of(check: &mut Tokens<'_>, types: &[Value]) -> Stopping<Expected> {
    let depth = check.state.scope().len();
    let tuple = crate::asking::function_drivers::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            Ok(luminus_rules::BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(types[position])?,
            })
        },
        |_, _, _, _| Ok(luminus_rules::DefaultPart::Written),
        |check, _, local| check.state.enter(None, local),
    );
    check.state.leave(depth);
    Ok(check.as_expected(&tuple?)?)
}

/// The claims that hold where the search stands: open, their mark on the
/// path.
fn holding(check: &mut Tokens<'_>) -> Vec<Claim> {
    let claims = check.claims().to_vec();
    claims
        .into_iter()
        .filter(|claim| {
            !check.entry_given_up(claim.until)
                && check.writer().solution(claim.until).is_none()
                && claim
                    .at
                    .is_none_or(|at| crate::state::path_index::on_the_path(check, at))
        })
        .collect()
}

/// The unknown whose solution ends the claim on a token in hand, where a
/// claim holds it here.
pub(super) fn claimed(check: &mut Tokens<'_>, local: Local, path: &[u32]) -> Option<Unknown> {
    holding(check)
        .into_iter()
        .rev()
        .find(|claim| {
            claim
                .token
                .as_ref()
                .is_some_and(|token| token.local == local && token.path == path)
        })
        .map(|claim| claim.until)
}

/// The claim a request waits on: the latest that holds here on what may
/// be a token of its former, at an address not proved apart from the one
/// asked; with the token claimed, where one is. A claim whose type has no
/// head yet may come to any former.
pub(super) fn blocking(
    check: &mut Tokens<'_>,
    node: Node,
    asked: &Asked,
) -> Stopping<Option<(Unknown, Option<Held>)>> {
    for claim in holding(check).into_iter().rev() {
        let Some(theirs) = read(check, claim.type_)? else {
            if check.waits_on(claim.type_)?.is_some() {
                return Ok(Some((claim.until, claim.token)));
            }
            continue;
        };
        if theirs.head != asked.head {
            continue;
        }
        if let Some(function) = asked.function
            && !theirs.function.is_some_and(|other| {
                check
                    .converts_as_it_stands(other, function)
                    .unwrap_or(false)
            })
        {
            continue;
        }
        if let (Some(at), Some(their_at)) = (asked.roles.address, theirs.roles.address) {
            let (address, their_address) = (asked.arguments[at], theirs.arguments[their_at]);
            if !is_open(check, address)? {
                let asked_address = crate::asking::addresses::read(check, address)?;
                let held_address = crate::asking::addresses::read(check, their_address)?;
                match crate::tokens::relation::relation(check, node, &asked_address, &held_address)?
                {
                    crate::tokens::relation::Relation::Apart => continue,
                    crate::tokens::relation::Relation::Other => {
                        if let Same::Apart = same_argument(
                            check,
                            node,
                            asked.types[at],
                            their_address,
                            address,
                            true,
                        )? {
                            continue;
                        }
                    }
                    crate::tokens::relation::Relation::Stopped(spent) => {
                        return Err(budget(check, node, spent));
                    }
                    _ => {}
                }
            }
        }
        return Ok(Some((claim.until, claim.token)));
    }
    Ok(None)
}

/// A request left to the end of its statement whose type waits on a
/// default where the search ran (`walk/call.rs`, `answered_last`), as `state:
/// A.State(instance)` before the default of `A`, claims what its type may
/// come to: a later request it could answer waits for it, so the two are
/// answered in the order of the source, though the later one's statement
/// ends first. It stands where the request stood, and ends when the
/// request is answered.
pub(crate) fn claimed_by_type(
    check: &mut Tokens<'_>,
    type_: Value,
    request: Unknown,
    later: &luminus_rules::Later,
) -> Stopping<()> {
    // Only a type that waits on a default: one a part fixes, as the
    // environment of a lambda (`walk/environment.rs`), is fixed by that part,
    // which the requests inside it are walked in.
    let Some(on) = check.waits_on(type_)? else {
        return Ok(());
    };
    let defaulted = crate::state::checker::unknowns(check)
        .get(on)
        .is_some_and(|entry| {
            matches!(
                entry.role,
                crate::state::unknowns::Purpose::Binder {
                    default: Some(_),
                    ..
                } | crate::state::unknowns::Purpose::Token {
                    default: Some(_),
                    ..
                }
            )
        });
    if !defaulted {
        return Ok(());
    }
    check.claim(Claim {
        token: None,
        type_,
        at: later.stands_at(),
        until: request,
        on,
        reserved: false,
    });
    Ok(())
}

/// A request that still holds moves reserved on the path to here, once
/// the claims are pressed and what that woke is taken up
/// (`walk/meetings.rs`, `pressed`): LUS2002 for what it waits on, where
/// that was left out, since no later statement fixes it for this path.
pub(crate) fn still_reserved(check: &mut Tokens<'_>) -> Stopping<()> {
    match holding(check).into_iter().find(|claim| claim.reserved) {
        Some(claim) => Err(crate::asking::unify::cannot_infer(check, claim.on)),
        None => Ok(()),
    }
}

/// The claims that hold on the path to here, pressed: the comparisons
/// their requests wait on asked at last, then the defaults of what they
/// wait on given, as at the end of its statement, each unknown once; only
/// those that reserved moves, where `reserved` says so. A claim that
/// still holds is left as it is: the moves of a request a default woke
/// are a walk, which the walk takes up (`walk/meetings.rs`, `pressed`).
pub(super) fn press(check: &mut Tokens<'_>, reserved: bool) -> Stopping<()> {
    let mut asked: Vec<Unknown> = Vec::new();
    while pressed_once(check, reserved, &mut asked)? {}
    Ok(())
}

/// A round of `press`, over the claims whose unknowns no round before
/// asked (`asked`): whether there was any.
pub(crate) fn pressed_once(
    check: &mut Tokens<'_>,
    reserved: bool,
    asked: &mut Vec<Unknown>,
) -> Stopping<bool> {
    let on: Vec<Unknown> = holding(check)
        .into_iter()
        .filter(|claim| claim.reserved || !reserved)
        .map(|claim| claim.on)
        .filter(|on| !asked.contains(on))
        .collect();
    if on.is_empty() {
        return Ok(false);
    }
    crate::tokens::stages::asked_for(check, &on)?;
    crate::tokens::stages::defaults_for(check, &on)?;
    asked.extend(on);
    Ok(true)
}

/// A step of the search for tokens that waits on an unknown, kept by
/// this layer (`Tokens::keep_postponed`) and taken up by the walk in turn with the
/// walks that wait (`walk/steps.rs`, `take_up_alone`).
pub(crate) enum TokensStep {
    /// A token of the scope around a lambda, read through its
    /// environment once the type of the environment is solved: the field
    /// of the environment binder, and how a message names the token
    /// (`in_front.rs`, `through`).
    Kept {
        binder: luminus_rules::Local,
        field: u32,
        text: String,
    },
    /// An address of a cell of a some-type walked where an address of a
    /// type that waits is asked: viewed once that type is known
    /// (`checked.rs`, `view_at`).
    View {
        node: Node,
        value: Typed,
        expected: Expected,
        values: Vec<Value>,
    },
    /// The moves of a request for a token whose part the deciders could
    /// not compare yet, written in the statement reserved for them
    /// (`keep_moves`).
    Moves(Box<Moves>),
}

impl TokensStep {
    /// Goes on with the step, where it stood.
    pub(crate) fn go_on(self, check: &mut Tokens<'_>) -> Stopping<Typed> {
        match self {
            // The subject of the field is told before the binder is
            // walked, so the use is of that field alone.
            Self::Kept { binder, field, .. } => {
                let subject = check.subject();
                let whole = check.variable(luminus_rules::Fresh::NEW, binder)?;
                Ok(check.projection(luminus_rules::Fresh::NEW, whole, &subject, field)?)
            }
            Self::View {
                node,
                value,
                expected,
                values,
            } => crate::tokens::checked::view_at(check, node, value, expected, values),
            Self::Moves(moves) => moves_written(check, *moves),
        }
    }
}

/// A step that waits, with what taking it up reads: the unknown that
/// stands for its term, whose type is the entry's; where it was walked;
/// the statement whose value it stood in, none at the top of a
/// definition; and the statement reserved in front of that one, which
/// the step fills where it may give a new value (`in_front::reserved`).
pub(crate) struct Postponed<S> {
    pub(crate) step: S,
    pub(crate) placeholder: Unknown,
    pub(crate) later: luminus_rules::Later,
    pub(crate) statement: Option<u32>,
    pub(crate) reservation: Option<Reservation>,
}

impl<S> Postponed<S> {
    /// The same, its step made another.
    pub(crate) fn map<T>(self, step: impl FnOnce(S) -> T) -> Postponed<T> {
        Postponed {
            step: step(self.step),
            placeholder: self.placeholder,
            later: self.later,
            statement: self.statement,
            reservation: self.reservation,
        }
    }
}

/// A step made to wait: the term that stands for it and its type, of
/// `type_` or an unknown where the step finds its type, and what taking
/// it up reads. A step that may give a new value, a call, a `match` or a
/// token read through an environment, is the name of a statement
/// reserved in front of the one in work, written as `in_front` says.
/// O(1).
pub(crate) fn postponed<S>(
    check: &mut Tokens<'_>,
    (step, in_front): (S, Option<(String, Option<Node>)>),
    type_: Option<Expected>,
    at: At,
) -> Stopping<(Typed, Postponed<S>)> {
    let began = check.began();
    let later = crate::state::path_index::later(check);
    let asked = match type_ {
        Some(type_) => type_,
        None => {
            let typed = crate::tokens::checked::unknown_type(check, at)?;
            check.as_expected(&typed)?
        }
    };
    let (placeholder, typed) = crate::tokens::checked::placeholder_at(check, asked, at)?;
    // The walk goes on where its placeholder was made, without the name
    // reserved for it. A call of a loop is a jump at the end of its path:
    // nothing stands in front of it.
    let (typed, reservation) = match in_front {
        Some(text) => match crate::tokens::in_front::reserved(check, text, began, &typed)? {
            Some((name, reservation)) => (name, Some(reservation)),
            None => (typed, None),
        },
        None => {
            check.began_unused(began)?;
            (typed, None)
        }
    };
    let statement = check
        .state
        .context()
        .last::<crate::state::context::OpenStatement>()
        .map(|open| open.0);
    Ok((
        typed,
        Postponed {
            step,
            placeholder,
            later,
            statement,
            reservation,
        },
    ))
}

/// Keeps a step of this layer until `on` is solved (`postponed`).
pub(crate) fn postpone(
    check: &mut Tokens<'_>,
    step: TokensStep,
    type_: Option<Expected>,
    on: Unknown,
    at: At,
) -> Stopping<Typed> {
    let in_front = match &step {
        TokensStep::Kept { text, .. } => Some((text.clone(), None)),
        TokensStep::View { .. } | TokensStep::Moves(_) => None,
    };
    let (typed, postponed) = postponed(check, (step, in_front), type_, at)?;
    keep(check, postponed, on, at);
    Ok(typed)
}

/// Keeps a step of this layer on `on`. O(1).
fn keep(check: &mut Tokens<'_>, postponed: Postponed<TokensStep>, on: Unknown, at: At) {
    let place = check.state.place(at);
    let index = check.keep_postponed(postponed);
    crate::state::checker::unknowns(check).wait_walk(on, Waiting::new(Waits::Tokens(index), place));
}

/// Whether a statement may be reserved in front of the statement in work
/// (`in_front::reserved`): code runs there, and a sequence stands to take
/// it.
pub(crate) fn may_reserve(check: &Tokens<'_>) -> bool {
    !matches!(check.standing(), luminus_rules::Standing::Erased)
        && crate::tokens::in_front::statement_began(check).is_some()
}

/// Keeps the moves of a request until `on` is solved, in a statement
/// reserved in front of the statement in work, of the tuple type `moves`
/// says (`tokens/waiting.rs`), opened at once into a name for each of its
/// two fields: those two names, the unknown its part is, and the event of
/// the log its part stands at. None where no statement may be reserved
/// (`may_reserve`), and then nothing is made. O(1) beside the type
/// written.
pub(crate) fn keep_moves<'s>(
    check: &mut Tokens<'s>,
    moves: crate::tokens::Moves,
    on: Unknown,
    at: At,
) -> Stopping<Option<MovesKept>> {
    let Some(statement) =
        crate::tokens::in_front::statement_began(check).filter(|_| may_reserve(check))
    else {
        return Ok(None);
    };
    // The moves stand in front of the statement, as the moves the search
    // writes at once do: their part is marked there.
    let (began, later) =
        crate::tokens::in_front::write_in_front(check, statement, (), |check, ()| {
            let began = check.began();
            (began, crate::state::path_index::later(check))
        });
    let mark = later.stands_at();
    let expected = moves.expected();
    let (placeholder, typed) = crate::tokens::checked::placeholder_at(check, expected, at)?;
    let text = format!(
        "the moves of {}",
        crate::tokens::in_front::as_written(check.state.statement(), moves.node())
    );
    let Some((local, reservation)) =
        crate::tokens::in_front::reserved_local(check, (text, None), began, &typed)?
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let node = moves.node();
    let Some(&[token, rest]) =
        crate::tokens::in_front::opened_names(check, node, local, 2)?.as_deref()
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    let statement = check
        .state
        .context()
        .last::<crate::state::context::OpenStatement>()
        .map(|open| open.0);
    let postponed = Postponed {
        step: TokensStep::Moves(Box::new(moves)),
        placeholder,
        later,
        statement,
        reservation: Some(reservation),
    };
    keep(check, postponed, on, at);
    Ok(Some(MovesKept {
        names: [token, rest],
        until: placeholder,
        mark,
    }))
}

/// The moves of a request kept until what it waits on is solved
/// (`keep_moves`): the two names the statement reserved for them opens
/// into, the token and what the moves leave; the unknown their part is;
/// and the event of the log their part stands at.
pub(crate) struct MovesKept {
    pub(crate) names: [luminus_rules::Local; 2],
    pub(crate) until: Unknown,
    pub(crate) mark: Option<u32>,
}

/// What a request that waits will take (`tokens/waiting.rs`): the token
/// it chose, where it chose one, and the type of what it may take, which
/// is that token's, or the request's own where its type waits; where its
/// moves stand, the event of the mark of their part; and the unknown they
/// fill, open while the claim holds.
#[derive(Clone)]
pub(crate) struct Claim {
    pub(crate) token: Option<Held>,
    pub(crate) type_: Value,
    pub(crate) at: Option<u32>,
    pub(crate) until: Unknown,
    /// What the request waits on, whose solution takes it up.
    pub(crate) on: Unknown,
    /// Whether its moves are reserved in front, so that what its path
    /// leaves holds a name whose type is known only once they are written.
    pub(crate) reserved: bool,
}
