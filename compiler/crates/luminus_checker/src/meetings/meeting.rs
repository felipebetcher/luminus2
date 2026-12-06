//! Where paths meet: the tokens the ends of a block, of a `match` and
//! the exits of a loop leave (`language/syntax.md`, Where paths meet;
//! `match`, Tokens). A block is a meeting of one path, so a token a
//! block gives back, by a call, a read through a cell or a binding,
//! leaves it as the tokens of a branch leave a `match`.
//!
//! **What crosses.** The first end that falls through fixes the tokens
//! that cross: every token live there, each at the type it has there. At
//! every other end each is asked: an outside token still unused on that
//! path is that token, and any other is a request of the search at the
//! type so far with its opened parts open, which compares each part it
//! fixes by conversion and by decided equality under what that path
//! holds, the content of an access among them, and casts the token to a
//! part proved the same, so that part converts where the meeting is
//! decided (`luminus_checker_tokens`, `content_taken`); where no token answers, the
//! token of its former that keeps the most of it. The end asks them as a
//! call asks its found binders: those that fix their address and part
//! first, and a token one answers is no candidate of another, so the
//! order of the scope chooses nothing. A token an end leaves
//! that nothing asked is LUS4023, and so is a request no token of its
//! former answers, or two that keep as much. After the `match`, an outside
//! token that every end left as it was is that token still, and does not
//! cross.
//!
//! An end no value reaches fixes nothing and is asked nothing: one in a
//! branch of a constructor that does not fit, where a value in scope is
//! of a type no constructor of which can be built, or, where a token is at
//! stake, where the hypotheses in scope contradict (`reached`; asked
//! nowhere else, since it changes nothing there). That is asked before
//! the end's value is walked, which decides whether the value is named,
//! and read again once it is (`met`, `ended_since`): a value whose walk
//! ended the path, as a read the search answered by the contradiction,
//! which leaves it in scope (`tokens::refuted_in_front`), makes the end
//! one no value reaches, and what it brought into scope, as the access
//! the read gives back, crosses nowhere. Its value is a statement,
//! and it gives the result as a body with no value gives it there: the
//! refutation of what the branch cannot hold (`statements.rs`,
//! `refuted_body`), after which its path ends with what it holds (`End`).
//! A meeting none of whose ends a value reaches is reached by no value
//! itself: nothing crosses, and where an end of it was refuted so and its
//! start was not known to be unreached, its tuple holds, after the opened
//! parts, an erased `Empty`, so what follows it holds a value of a type no
//! constructor of which can be built, which the search and every later
//! end read in one lookup (`language/tokens.md`, Where the hypotheses
//! contradict). An end unreached by rule 5 or a constructor that does not
//! fit needs none of this: the rules' count reads its path as ended. Lean closes such a goal by `absurd`; Rust types a `match`
//! whose arms all diverge as `!` and reads the code after it as
//! unreachable; Silicon joins only the branches whose path condition is
//! feasible, and verifies nothing past a point none reaches.
//!
//! **What opens.** Two types are compared from the top, each before any
//! definition in it is unfolded: a part that converts is kept; where both
//! are one former, constructor or declared member called on arguments,
//! the arguments are compared in turn; any other part is opened, and so
//! is a part that names a local of the `match` at the first end. The
//! former of the token is never opened. This is anti-unification, the
//! least general generalization of two terms (Plotkin, "A note on
//! inductive generalization", 1970; Reynolds, "Transformational systems
//! and the algebraic structure of atomic formulas", 1970), with a part
//! that holds one value at every end, in one token or in several, one
//! erased field (Shared), as Plotkin's same pair of disagreeing terms is
//! one variable.
//!
//! **Read back.** Where the `match` is on a variable, a part its ends
//! leave different is the `match` of the variable over what each end
//! leaves, written once the ends are walked (`read_back`): each end knows
//! the constructor of the variable there, and a later `match` on it reads
//! the part back, since the variable is that constructor in each branch.
//! A part that names a field a branch binds, or two ends of one
//! constructor that leave it different, or a branch of the default, keep
//! it an erased field, as on any other scrutinee.
//!
//! **Waiting in place of walking twice.** What crosses and what opens is
//! known once every end is walked, and the result of the `match` is what
//! each end is checked against. So the result is an unknown type made
//! outside the `match`, and each end, once it has walked its value, ended
//! its cells and answered what crosses, is a step of the walk that waits
//! on it (`steps.rs`, `Step::Meet`). When the `match` is walked the
//! meeting is decided and the result solved: the value alone where
//! nothing crosses and nothing is written, else the tuple of the written
//! names, the value, the opened parts, erased, and the tokens. Each end is
//! then taken up where it stood and gives its value or its tuple. No
//! branch is walked twice and nothing is undone.
//!
//! A rule that reads the result before the ends are walked (a `cast`
//! written for a proof, `casts.rs`, `transport`; a proof or a class
//! of a quotient taken apart; a motive refined for a scrutinee; a join
//! point of shared rows; a statement that takes a value apart) decides the
//! meeting first, with nothing crossing (`decided_before`). A call of a
//! loop that comes back decides the meeting of the loop's exits over the
//! ends walked before it (`decided_where_read`); each end after it answers
//! what crosses and gives its tuple at once, at the result decided.
//!
//! **Logs** (`language/syntax.md`, Where paths meet, Logs). Each token
//! live where the meeting began whose former declares a log is noted
//! (`begin`). A token that crosses takes as the start of each of its
//! logs the index there of the one it stands for: itself, the outside
//! token a loop's binder stands for, or else the one of its former that
//! keeps the most of its other arguments, where those that keep as much
//! have one index there, and the log's monoid at that one's arguments,
//! which stand at every end and after the meeting (`logged`); with none
//! its index is a part as any other. At each end a value reaches, once what crosses is answered,
//! the start is taken off the index its token has there
//! (`log_entries::taken_off`, `entries_left`). Where the index differs
//! between the ends, the part opened there is the entries, a part of its
//! own kind (`Opening::Entries`): its value at each end is what the end
//! added, it is shared, kept or read back over a variable as any other,
//! and the token's type after is `join(start, part)` there. An end whose
//! index does not hold the start so is LUS2001 there, a log only grows
//! (`opened_at`); each other end gives its token cast along the laws the
//! taking off used (`entries_cast`). A meeting no value reaches, an end
//! pressed for a request that waits and the exits of a loop add nothing
//! to this: an end no value reaches takes nothing off, and the press comes
//! before what an end leaves is read.
//!
//! Time: at each end, O(the tokens of the scope) to read what is live,
//! and for each token that crosses one request of the search, with the
//! tokens answered before it aside, and one comparison, O(the parts of
//! its type), and for each of its logs with a
//! start one taking off, O(the layers its index adds); to decide, O(the
//! opened parts squared times the ends) to share them. Space: for each
//! end, one token for each that crosses, and the entries of each log.

use luminus_checker_asking::heads::Most;
use luminus_checker_state::checker::Reading as _;
use luminus_diagnostics::{Code, Message};
use luminus_reduced::Node;
use luminus_rules::Nesting;
use luminus_rules::terms::{Read as _, Unknown};
use luminus_rules::{BinderPart, DefaultPart, Expected, Fresh, Typed, Value};

use crate::walk::layer::Walking;
use luminus_checker_asking::heads::{argument_types, arguments, covering, differing, most};
use luminus_checker_asking::token_requests::Held;
use luminus_checker_state::checker::{Stop, Stopping, Tried, node as at_node};

/// A `match` whose ends meet, in work or decided.
pub(crate) struct Meeting<'s> {
    /// The result of the `match`, an unknown type until every end is
    /// walked.
    result: Expected,
    /// How deep the scope was where the `match` began: a local bound
    /// since is its own.
    depth: usize,
    /// The names it writes that are read after it.
    written: Vec<&'s str>,
    /// The values used once a loop carries that are read after it by a
    /// name and are no tokens: each comes back by that name.
    handed: Vec<luminus_checker_asking::heads::Handed<'s>>,
    /// The type of its value, as the `match` was asked it.
    value: Expected,
    /// The tokens live where it began whose former declares a log: where
    /// each log of a token that crosses starts (`Logged`).
    starts: Vec<Held>,
    /// What crosses, fixed by the first end that falls through.
    crossing: Option<Vec<Crossing>>,
    /// For each end, in the order walked, the token that answers each
    /// that crosses there, or why no value reaches it, where it is asked
    /// nothing.
    ends: Vec<End>,
    decided: Option<Decided>,
    /// The result of each loop's join point whose result is this one's,
    /// an unknown under its binders, with the locals they stand for and
    /// where they begin.
    inner: Vec<Inner>,
    /// The node of the part whose ends meet.
    node: Node,
    /// Where it is a `match` on a variable, the variable, and for each
    /// end, in the order walked, the number of the constructor the
    /// variable is there, none where the end knows of none.
    over: Option<(
        luminus_rules::Local,
        Vec<Option<luminus_rules::terms::ConstructorNumber>>,
    )>,
    /// Whether no value reached where it began: a branch of a constructor
    /// that does not fit stood around it, or a value of a type no
    /// constructor of which can be built was in scope. What follows it
    /// reads that as its start did, and it adds no `Empty` of its own.
    begun_unreached: bool,
    /// Whether it was decided where a call read it, before every end was
    /// walked (`decided_where_read`): an end after may be reached, so it
    /// gives no `Empty`.
    read_early: bool,
    /// Whether the rows read its value over a scrutinee they abstract
    /// (`decided_if_read`): an end then reads it at the motive at the
    /// constructor of its branch, which no refinement gives.
    abstracted: bool,
}

/// The meetings of the definition in work, in work or decided, each
/// changed in place as its ends are walked: an attempt given up takes
/// back what it changed of one and the ones it opened
/// (`luminus_checker_state`, `checker.rs`, `Attempt`).
pub(crate) type Meetings<'s> = luminus_structures::TrailedRows<Meeting<'s>, Change>;

/// What undoes a change to a meeting in place: what the change
/// overwrote.
pub(crate) enum Change {
    /// An end walked: it is taken off, and its constructor where the
    /// meeting is over a variable.
    Ended,
    Crossing(Option<Vec<Crossing>>),
    /// The parts opened of a token that crosses grew from this length.
    OpenedGrew {
        at: usize,
        length: usize,
    },
    Opened {
        at: usize,
        before: Vec<Vec<u32>>,
    },
    Decided(Option<Decided>),
    Inner(Vec<Inner>),
    InnerPushed,
    ReadEarly(bool),
    Abstracted(bool),
    Over,
}

impl luminus_structures::Undo<Meeting<'_>> for Change {
    fn undo(self, meeting: &mut Meeting<'_>) {
        match self {
            Self::Ended => {
                meeting.ends.pop();
                if let Some((_, ends)) = meeting.over.as_mut() {
                    ends.pop();
                }
            }
            Self::Crossing(before) => meeting.crossing = before,
            Self::OpenedGrew { at, length } => {
                if let Some(crossing) = meeting.crossing.as_mut() {
                    crossing[at].opened.truncate(length);
                }
            }
            Self::Opened { at, before } => {
                if let Some(crossing) = meeting.crossing.as_mut() {
                    crossing[at].opened = before;
                }
            }
            Self::Decided(before) => meeting.decided = before,
            Self::Inner(before) => meeting.inner = before,
            Self::InnerPushed => {
                meeting.inner.pop();
            }
            Self::ReadEarly(before) => meeting.read_early = before,
            Self::Abstracted(before) => meeting.abstracted = before,
            Self::Over => meeting.over = None,
        }
    }
}

/// The result of a loop's join point, read under its binders.
#[derive(Clone)]
pub(crate) struct Inner {
    unknown: Unknown,
    rebinding: luminus_checker_asking::heads::Rebinding,
    level: luminus_checker_asking::heads::WriterLevel,
    open: usize,
}

/// A token that crosses: the outside token the first end left unspent,
/// where it is one, its type at that end, and the parts of that type
/// opened, each by the positions of the arguments on the way down from
/// the top.
pub(crate) struct Crossing {
    outside: Option<(luminus_rules::Local, Vec<u32>)>,
    /// The outside local it is or stands for, by which it is named after.
    origin: Option<luminus_rules::Local>,
    type_: Value,
    /// While the ends are walked, the parts opened so far, which the
    /// requests of the next end hold open; from the decision on, what
    /// opens, read again over every end.
    opened: Vec<Vec<u32>>,
    /// The logs of its former that have a start where the meeting began.
    logs: Vec<Logged>,
}

/// A log of a token that crosses, with where it starts: the index there
/// of the token of its former live where the meeting began.
#[derive(Clone, Copy)]
struct Logged {
    log: luminus_checker_asking::log_entries::Log,
    start: Value,
}

/// A part of a token's type opened where paths meet.
#[derive(Clone, PartialEq, Eq)]
enum Opening {
    /// The argument at the path, by the positions of the arguments on the
    /// way down from the top.
    Argument(Vec<u32>),
    /// The entries each end added to the start of the log of this place
    /// among the crossing's `logs`: the index there is `join(start, it)`.
    Entries(usize),
}

/// An opened part: the crossings, and the part of each, it stands for.
type Opened = Vec<(usize, Opening)>;

/// What the meeting decided.
pub(crate) struct Decided {
    /// The crossings that cross, by their places.
    crosses: Vec<usize>,
    /// The opened parts, each one erased field of the tuple: for each,
    /// the crossings and parts it stands for.
    shared: Vec<Opened>,
    /// The opened parts that are the `match` of the variable over what
    /// each end leaves, with that value: no field of the tuple.
    read: Vec<(Opened, Value)>,
    /// Whether the result is the tuple, or the value alone.
    tuple: bool,
    /// Whether no end is reached by a value: the tuple then holds, after
    /// the opened parts, an erased value of `Empty`, which each end gives
    /// by its refutation, so what follows the meeting stands where the
    /// hypotheses contradict.
    unreached: bool,
}

/// An end of a meeting as it was met.
enum End {
    /// A value reaches it: the token that answers each that crosses.
    Reached(Reached),
    /// In a branch of a constructor that does not fit, or where a value in
    /// scope is of a type no constructor of which can be built: the
    /// rules' count reads that the path has ended there.
    Ended,
    /// Where a token is at stake and the hypotheses contradict: it gives
    /// the refutation, after which its path ends.
    Refuted,
}

/// An end a value reaches.
struct Reached {
    /// The token that answers each that crosses.
    answers: Vec<Held>,
    /// For each that crosses, for each of its `logs`, what its answer's
    /// index added to the start, none where it does not hold the start so.
    entries: Vec<Vec<Option<luminus_checker_asking::log_entries::Taken>>>,
    node: Node,
}

impl End {
    /// The tokens that answer what crosses, where a value reaches it.
    fn answers(&self) -> Option<&Vec<Held>> {
        match self {
            End::Reached(reached) => Some(&reached.answers),
            End::Ended | End::Refuted => None,
        }
    }
}

/// Why a value reaches an end, or does not (`reached`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    Reached,
    Ended,
    Refuted,
}

/// What an end gives once the meeting is decided: its value, walked
/// where it stood.
pub(crate) struct Given {
    pub(crate) meeting: usize,
    pub(crate) end: usize,
    pub(crate) value: EndValue,
}

/// The value of an end: the name of the statement it was bound as, or the
/// part as walked, which the end gives as it is.
pub(crate) enum EndValue {
    Named(luminus_rules::Local),
    Part(Typed),
}

/// A `match` whose ends meet begins: its result, an unknown type, and its
/// place among `CheckerState::meetings`.
pub(crate) fn begin<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (written, handed): (Vec<&'s str>, Vec<luminus_checker_asking::heads::Handed<'s>>),
    value: Expected,
) -> Stopping<(usize, Expected)> {
    let result = crate::expression::unknown_expected(check, node)?;
    let depth = check.state.scope().len();
    let begun_unreached =
        check.is_unreached() || luminus_checker_asking::unify::never_built_here(check)?.is_some();
    let mut starts = Vec::new();
    for (_, held) in luminus_checker_asking::unify::live_held(check)? {
        if !luminus_checker_asking::log_entries::log_positions(check, held.type_)?.is_empty() {
            starts.push(held);
        }
    }
    check.meetings.push(Meeting {
        begun_unreached,
        starts,
        read_early: false,
        result,
        depth,
        written,
        handed,
        value,
        crossing: None,
        ends: Vec::new(),
        decided: None,
        inner: Vec::new(),
        node,
        over: None,
        abstracted: false,
    });
    Ok((check.meetings.len() - 1, result))
}

/// An end of a `match` whose ends meet: its value made and the scope
/// it leaves closed by the one end of a path (`paths.rs`, `closed`),
/// what crosses answered, and then a step that waits for the meeting to
/// be decided.
pub(crate) fn end<'s>(
    check: &mut Walking<'s>,
    at: crate::paths::path_end::End,
    (ends, value): (usize, Option<Node>),
    expected: Expected,
) -> Stopping<Typed> {
    let node = at.node;
    let meeting = check
        .frames
        .get::<crate::writes::Ends>(ends)
        .meeting()
        .ok_or(luminus_rules::Wrong::malformed())?;
    // A meeting decided before its ends were walked, with nothing
    // crossing, gives each end's value, or its tuple, as any part does,
    // at the type its branch is checked at (`decided_asked`). One where
    // tokens cross answers them at each end first (`met`). An end no value
    // reaches gives the refutation, and its path ends there with what it
    // holds.
    if let Some(tuple) = decided_with_nothing_crossing(check, meeting) {
        let asked = decided_asked(check, (ends, meeting), tuple, expected)?;
        let reach = reached(check, node, meeting)?;
        let closed = crate::paths::path_end::closed(check, at, value, |check, _| {
            named_value(check, node, value, asked)
        })?;
        let reach = ended_since(check, reach)?;
        if reach == Reach::Refuted {
            return refuted(check, node, expected);
        }
        return match tuple {
            true => crate::writes::exit(check, node, ends, closed, expected),
            false => match closed.given() {
                crate::paths::path_end::Given::Named(local) => {
                    let typed = check.variable(Fresh::NEW, local)?;
                    luminus_checker_tokens::checked::checked(check, node, typed, expected)
                }
                crate::paths::path_end::Given::Part(_) | crate::paths::path_end::Given::Nothing => {
                    crate::blocks::block::block_value(check, node, None, Some(expected))
                }
            },
        };
    }
    let asked = value_asked(check, ends, meeting)?;
    // The value is made first. It is a statement where the scope it
    // leaves closes something after it, as a cell it reads, or where a
    // token is live: what the value asks of the search is answered at the
    // end of that statement, before what the end leaves is read, a move
    // of the search may stand between it and the tuple, and the tuple
    // takes it inside its rule. Otherwise it is the part as walked, which
    // the end gives as it is. At an end no value reaches it is a
    // statement too, which stands before the refutation the end gives.
    let reach = reached(check, node, meeting)?;
    let tuple = tuple_asked(check, reach, meeting)?;
    let closed = crate::paths::path_end::closed(check, at, value, |check, closing| {
        match closing || tuple || reach == Reach::Refuted {
            true => named_value(check, node, value, asked),
            false => crate::blocks::block::block_value(check, node, value, Some(asked))
                .map(crate::paths::path_end::Given::Part),
        }
    })?;
    let value = match closed.given() {
        crate::paths::path_end::Given::Named(local) => EndValue::Named(local),
        crate::paths::path_end::Given::Part(part) => EndValue::Part(part),
        crate::paths::path_end::Given::Nothing => {
            return Err(luminus_rules::Wrong::malformed().into());
        }
    };
    met(check, node, (meeting, reach), value, expected)
}

/// Where a meeting is decided and no token crosses it, whether its
/// result is a tuple; none otherwise.
fn decided_with_nothing_crossing(check: &Walking<'_>, meeting: usize) -> Option<bool> {
    check.meetings[meeting]
        .decided
        .as_ref()
        .filter(|decided| decided.crosses.is_empty())
        .map(|decided| decided.tuple)
}

/// The type an end's value is asked at: the value of the meeting, as the
/// part in work reads it where the end stands, under the binders of a
/// loop's body where the loop's exits meet.
fn value_asked(check: &mut Walking<'_>, ends: usize, meeting: usize) -> Stopping<Expected> {
    let outside = check.meetings[meeting].value;
    let here = check.frames.get::<crate::writes::Ends>(ends).value();
    if here == outside.type_() {
        return Ok(outside);
    }
    let typed = check.written_typed(here)?;
    Ok(check.as_expected(&typed)?)
}

/// The type an end's value is asked at once its meeting is decided: its
/// place in what the end gives at the type expected there, which is the
/// result of the `match` with the scrutinee read as the constructor of the
/// branch, by the rules' refinement where the scrutinee is a variable
/// and by the motive where the rows abstract it (`rows.rs`). Where the end
/// gives the value alone, that is the type expected. Where it gives the
/// tuple, a refinement reads the value of the meeting so where the end
/// stands (`value_asked`); over an abstracted scrutinee it is the field
/// `value` of the tuple type expected, after the names written at their
/// values there, where they fit it: where one does not, the rule of the
/// tuple says so (`writes.rs`, `exit`). O(the names written).
fn decided_asked(
    check: &mut Walking<'_>,
    (ends, meeting): (usize, usize),
    tuple: bool,
    expected: Expected,
) -> Stopping<Expected> {
    if !tuple {
        return Ok(expected);
    }
    let asked = value_asked(check, ends, meeting)?;
    if !check.meetings[meeting].abstracted {
        return Ok(asked);
    }
    let written = check.meetings[meeting].written.clone();
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let weak = check.weak_head(expected.type_())?;
        let mut telescope = check.open(weak)?;
        for name in written {
            let local = crate::writes::current_local(check, name)?;
            if luminus_checker_asking::unify::give_fitted(
                check,
                &mut telescope,
                Value::Local(local),
            )
            .refused_as_none()?
            .is_none()
            {
                return Ok(Tried::GivenUp(()));
            }
        }
        Ok(Tried::Kept(check.parameter_expected(&telescope)?))
    })?;
    Ok(match tried {
        Tried::Kept(field) => field,
        Tried::GivenUp(()) => asked,
    })
}

/// Whether an end of a meeting gives what is made of its value inside a
/// tuple, or what it holds to a move of the search: where names are
/// written or handed, a token crosses, or a token is live where the end
/// is reached.
fn tuple_asked(check: &mut Walking<'_>, reach: Reach, meeting: usize) -> Stopping<bool> {
    let reached = reach == Reach::Reached;
    let at = &check.meetings[meeting];
    let asks = reached
        && at
            .crossing
            .as_ref()
            .is_some_and(|crossing| !crossing.is_empty());
    Ok(!at.written.is_empty()
        || !at.handed.is_empty()
        || asks
        || (reached && !luminus_checker_asking::unify::live_held(check)?.is_empty()))
}

/// A `break` of a loop whose exits meet: its value, named where the path
/// closed (`paths.rs`), or the block's with none, made here.
pub(crate) fn broken<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (ends, meeting): (usize, usize),
    closed: crate::paths::path_end::Closed,
    expected: Expected,
) -> Stopping<Typed> {
    crate::writes::exit_tried(check, node, ends)?;
    let asked = value_asked(check, ends, meeting)?;
    if decided_with_nothing_crossing(check, meeting).is_some() {
        return crate::writes::exit(check, node, ends, closed, expected);
    }
    let reach = reached(check, node, meeting)?;
    let value = match closed.given() {
        crate::paths::path_end::Given::Named(local) => EndValue::Named(local),
        crate::paths::path_end::Given::Part(part) => EndValue::Part(part),
        crate::paths::path_end::Given::Nothing => {
            match tuple_asked(check, reach, meeting)? || reach == Reach::Refuted {
                true => match named_value(check, node, None, asked)? {
                    crate::paths::path_end::Given::Named(local) => EndValue::Named(local),
                    crate::paths::path_end::Given::Part(_)
                    | crate::paths::path_end::Given::Nothing => {
                        return Err(luminus_rules::Wrong::malformed().into());
                    }
                },
                false => EndValue::Part(crate::blocks::block::block_value(
                    check,
                    node,
                    None,
                    Some(asked),
                )?),
            }
        }
    };
    met(check, node, (meeting, reach), value, expected)
}

/// Whether a value reaches the end where the walk stands: it is in no
/// branch of a constructor that does not fit, no value in scope is of a
/// type no constructor of which can be built (rule 5 of
/// `language/theory.md`, Rules), and, where a token is at stake (one
/// live there, or one the meeting fixed to cross), the hypotheses in
/// scope do not contradict (`language/tokens.md`, Where the hypotheses
/// contradict).
fn reached(check: &mut Walking<'_>, node: Node, meeting: usize) -> Stopping<Reach> {
    if check.is_unreached() || luminus_checker_asking::unify::never_built_here(check)?.is_some() {
        return Ok(Reach::Ended);
    }
    let at_stake = check.meetings[meeting]
        .crossing
        .as_ref()
        .is_some_and(|crossing| !crossing.is_empty())
        || !luminus_checker_asking::unify::live_held(check)?.is_empty();
    Ok(
        match at_stake && luminus_checker_tokens::contradicts_where_paths_meet(check, node)? {
            true => Reach::Refuted,
            false => Reach::Reached,
        },
    )
}

/// An end its value has ended since it was asked whether a value reaches
/// it, as one that gives a value of a type no constructor of which can be
/// built, or where the search answered a request of the value by the
/// contradiction and left it in scope (`tokens::refuted_in_front`): the
/// rules' count reads that path as ended, and it gives its value as
/// such an end does. So what the value brings into scope, as the access a
/// read answered so gives back, is asked nothing. Asked once the value is
/// made: by `met`, which is handed it, and where a meeting decided before
/// its end names the value.
fn ended_since(check: &mut Walking<'_>, reach: Reach) -> Stopping<Reach> {
    if reach != Reach::Ended
        && (check.is_unreached()
            || luminus_checker_asking::unify::never_built_here(check)?.is_some())
    {
        return Ok(Reach::Ended);
    }
    Ok(reach)
}

/// The requests that wait on the path to here, answered before what the
/// path leaves is read where it meets another (`met`; `loop_heads.rs`,
/// `path`): such a reading takes apart where it stands, and the rest of
/// its block is read under it, so it presses them by the last step of
/// unification, where paths meet (`luminus_checker_tokens`, `stages.rs`,
/// `pressed`). Each round takes up what woke, held or not, the moves of a
/// request among it, and presses what the claims that reserved moves on
/// the path wait on (`waiting.rs`, `claims_wait`). A request that still
/// waits is LUS2002 for what it waits on.
/// Time: a round for each request that waits again once taken up, each
/// the comparisons that wait on what it waits on.
// tidy(forces_wait paths_meet): what a path leaves is read where paths meet (`language/tokens.md`,
// A request that waits)
pub(crate) fn pressed(check: &mut Walking<'_>) -> Stopping<()> {
    let at = luminus_checker_tokens::stages::Boundary::paths_meet();
    luminus_checker_tokens::stages::pressed(check, at, |check| {
        luminus_checker_asking::unify::at_an_end(check, crate::walk::steps::drain)?;
        luminus_checker_tokens::waiting::claims_wait(check, true)
    })
}

/// An end once its value is made and its cells ended: what crosses
/// answered, then a step that waits for the meeting to be decided.
/// `reach` is what was asked before the value was walked, and whether
/// the value ended the path since is read here, where the value is.
// tidy(decides meetings_pressed): an end of a `match` or a block, before what crosses is read
fn met<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (meeting, reach): (usize, Reach),
    value: EndValue,
    expected: Expected,
) -> Stopping<Typed> {
    // What the end leaves is read here, so a request on its path that
    // waits is answered first (`pressed`).
    crate::meetings::meeting::pressed(check)?;
    let reach = ended_since(check, reach)?;
    // An end in a branch no value reaches fixes nothing and is asked
    // nothing: it need not leave what the others leave.
    let first = reach == Reach::Reached && check.meetings[meeting].crossing.is_none();
    // What the value holds it gives: it is no token that crosses.
    let given = match &value {
        EndValue::Named(local) => Some(*local),
        EndValue::Part(_) => None,
    };
    let answers = match (reach, first) {
        (Reach::Ended, _) => End::Ended,
        (Reach::Refuted, _) => End::Refuted,
        (Reach::Reached, first) => {
            let answers = match first {
                true => fixed(check, node, meeting, given)?,
                false => answered(check, node, meeting, given)?,
            };
            let entries = entries_left(check, meeting, &answers)?;
            End::Reached(Reached {
                answers,
                entries,
                node,
            })
        }
    };
    let on = constructor_here(check, meeting)?;
    let end = check.meetings[meeting].ends.len();
    check.meetings.change(meeting, |at| {
        at.ends.push(answers);
        if let Some((_, ends)) = at.over.as_mut() {
            ends.push(on);
        }
        ((), Change::Ended)
    });
    // A written record whose fields were written is bound whole here,
    // where a statement can stand in front.
    let written = check.meetings[meeting].written.clone();
    for name in written {
        if let Some((local, _)) = luminus_checker_asking::heads::local_of(check, name) {
            crate::places::records::whole(check, node, name, local)?;
        }
    }
    // An end no value reaches gives the refutation where it stands, at
    // the result whatever it comes to: its path ends there, in its branch,
    // and nothing it gives waits on the meeting (`language/syntax.md`,
    // `match`, A branch that contradicts). So whoever reads the path
    // after the `match`, as the search's index, reads the branch ended
    // where it ends.
    if matches!(check.meetings[meeting].ends[end], End::Refuted) {
        return match value {
            EndValue::Named(_) => refuted(check, node, expected),
            EndValue::Part(_) => Err(luminus_rules::Wrong::malformed().into()),
        };
    }
    let given = Given {
        meeting,
        end,
        value,
    };
    // A meeting decided before this end, where tokens cross, gives the
    // end's tuple at once, at the result decided.
    if check.meetings[meeting].decided.is_some() {
        return give(check, node, given, expected);
    }
    let Some(on) = check.waits_on(expected.type_())? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let holds = match &given.value {
        EndValue::Part(part) => Some(part.holds_what()),
        EndValue::Named(_) => None,
    };
    let step = crate::walk::steps::Step::Meet {
        node,
        given,
        expected,
    };
    let placeholder = crate::walk::steps::postpone(check, step, Some(expected), on, at_node(node))?;
    Ok(match holds {
        Some(holds) => placeholder.holding_as(holds),
        None => placeholder,
    })
}

/// The value of an end as a statement with no name, of the type of the
/// value of the `match`: the one written, or the block's with none, whose
/// fields left out are found there.
fn named_value(
    check: &mut Walking<'_>,
    node: Node,
    value: Option<Node>,
    asked: Expected,
) -> Stopping<crate::paths::path_end::Given> {
    let named = crate::statement_end::ends::ended(check, |check| match value {
        Some(value) => crate::blocks::block::bind_unnamed(check, value, Some(asked.type_())),
        None => crate::blocks::block::bind_walked_value(check, node, &mut |check| {
            crate::blocks::block::block_value(check, node, None, Some(asked))
        }),
    })?;
    Ok(crate::paths::path_end::Given::Named(named))
}

/// What the first end that falls through leaves fixes what crosses:
/// every token live there, each with the parts opened that name a local
/// of the `match`.
fn fixed(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
    given: Option<luminus_rules::Local>,
) -> Stopping<Vec<Held>> {
    let depth = check.meetings[meeting].depth;
    let live = left(check, given)?;
    let mut crossing = Vec::with_capacity(live.len());
    let mut answers = Vec::with_capacity(live.len());
    for (position, held) in live {
        let outside = (position < depth).then(|| (held.local, held.path.clone()));
        // A token a loop carries stands for the outside one it was.
        let origin = match held.path.is_empty() {
            true => {
                let origin = check.state.origin_of(held.local);
                let level = check
                    .state
                    .locals()
                    .get(&origin)
                    .map(|&binder| check.state.binders()[binder as usize].level as usize);
                level.is_some_and(|level| level < depth).then_some(origin)
            }
            false => None,
        };
        let mut opened = Vec::new();
        if let Some(arguments) = arguments(check, held.type_)? {
            for (at, argument) in arguments.into_iter().enumerate() {
                inside(check, argument, depth, vec![at as u32], &mut opened)?;
            }
        } else if names_inside(check, held.type_, depth)? {
            return Err(stays_in_branch(check, node));
        }
        let logs = logged(check, meeting, &held, origin)?;
        crossing.push(Crossing {
            outside,
            origin,
            type_: held.type_,
            opened,
            logs,
        });
        answers.push(held);
    }
    check.meetings.change(meeting, |at| {
        ((), Change::Crossing(at.crossing.replace(crossing)))
    });
    Ok(answers)
}

/// The logs of a token that crosses with their starts: for each log its
/// former declares, the index there of the token of that former live
/// where the meeting began that it stands for. That is the token itself
/// where the first end left it unspent, or the outside one a loop's
/// binder stands for; else the one that keeps the most of its arguments
/// that are no log (`covering`), where those that keep as much have one
/// index at each log. None where no token of its former was live there:
/// its index is then a part as any other.
// tidy(decides converts_with_parts_open): the starts of a log that keep as much, one where their
// indices are one
fn logged(
    check: &mut Walking<'_>,
    meeting: usize,
    held: &Held,
    origin: Option<luminus_rules::Local>,
) -> Stopping<Vec<Logged>> {
    let starts = check.meetings[meeting].starts.clone();
    if starts.is_empty() {
        return Ok(Vec::new());
    }
    let positions = luminus_checker_asking::log_entries::log_positions(check, held.type_)?;
    if positions.is_empty() {
        return Ok(Vec::new());
    }
    let itself = starts.iter().find(|start| {
        (start.local == held.local && start.path == held.path)
            || (start.path.is_empty() && Some(start.local) == origin)
    });
    let chosen: Vec<Held> = match itself {
        Some(start) => vec![start.clone()],
        None => {
            let former = luminus_checker_asking::token_requests::token_head(check, held.type_)?;
            let mut candidates = Vec::new();
            for start in starts {
                if former.is_none()
                    || luminus_checker_asking::token_requests::token_head(check, start.type_)?
                        != former
                {
                    continue;
                }
                let mut differ = differing(check, held.type_, &[], start.type_)?;
                differ.retain(|path| {
                    !positions
                        .iter()
                        .any(|&position| path.first() == Some(&(position as u32)))
                });
                candidates.push((start, differ));
            }
            covering(candidates)
        }
    };
    let Some(first) = chosen.first() else {
        return Ok(Vec::new());
    };
    // The monoid takes the index too: read at an end's, it would hold a
    // variable of that end's scope, and the type written after the
    // meeting would hold what `join(start, part)` opens to, not the call.
    let logs = luminus_checker_asking::log_entries::logs_of(check, first.type_)?;
    let mut logged = Vec::with_capacity(logs.len());
    for log in logs {
        let at = [log.position as u32];
        let Some((start, _)) = part_at(check, first.type_, &at)? else {
            return Ok(Vec::new());
        };
        for other in &chosen[1..] {
            match part_at(check, other.type_, &at)? {
                Some((index, _)) if check.converts_with_parts_open(index, start)? => {}
                _ => return Ok(Vec::new()),
            }
        }
        logged.push(Logged { log, start });
    }
    Ok(logged)
}

/// What each token an end leaves for those that cross added to the start
/// of each of its logs, taken off where the end stands
/// (`log_entries::taken_off`): none for a log whose index there does not
/// hold the start under what the path added.
fn entries_left(
    check: &mut Walking<'_>,
    meeting: usize,
    answers: &[Held],
) -> Stopping<Vec<Vec<Option<luminus_checker_asking::log_entries::Taken>>>> {
    let mut entries = Vec::with_capacity(answers.len());
    for (at, held) in answers.iter().enumerate() {
        let logs = check.meetings[meeting]
            .crossing
            .as_ref()
            .map_or_else(Vec::new, |crossing| crossing[at].logs.clone());
        let mut taken = Vec::with_capacity(logs.len());
        for Logged { log, start } in logs {
            let position = log.position as u32;
            let Some((index, _)) = part_at(check, held.type_, &[position])? else {
                taken.push(None);
                continue;
            };
            let path = [
                luminus_rules::Step::Unfold,
                luminus_rules::Step::Argument(position),
            ];
            taken.push(luminus_checker_asking::log_entries::taken_off(
                check,
                luminus_checker_asking::shapes::Stands::AsItStands,
                &log,
                start,
                (index, &path),
            )?);
        }
        entries.push(taken);
    }
    Ok(entries)
}

/// What an end after the first answers for each token that crosses, and
/// the parts its answers open. The end asks them as a call asks its
/// found binders (`luminus_checker_tokens`, `search_call`): first an
/// outside token still unused, which is that token, and each request
/// whose address and part no opened part holds open, which its address
/// chooses; then the rest in order. A token one answers answers no
/// other, so the order of the tokens in scope changes nothing.
pub(crate) fn answered(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
    given: Option<luminus_rules::Local>,
) -> Stopping<Vec<Held>> {
    let count = check.meetings[meeting]
        .crossing
        .as_ref()
        .map_or(0, Vec::len);
    let mut answers: Vec<Option<Held>> = vec![None; count];
    for first in [true, false] {
        for at in 0..count {
            if answers[at].is_some() {
                continue;
            }
            let (outside, type_, opened) = {
                let crossing = &check.meetings[meeting].crossing.as_ref().unwrap()[at];
                (
                    crossing.outside.clone(),
                    crossing.type_,
                    crossing.opened.clone(),
                )
            };
            // An outside token still unused on this path is that token.
            if let Some((local, path)) = outside
                && luminus_checker_state::path_index::spent(check, local, &path)?.is_none()
                && let Some(held) = live_as(check, local, &path)?
            {
                answers[at] = Some(held);
                continue;
            }
            if first && !place_fixed(check, node, (type_, &opened))? {
                continue;
            }
            let taken: Vec<Held> = answers.iter().flatten().cloned().collect();
            let held = match request(check, node, (type_, &opened), (&taken, given))? {
                Some(held) => held,
                None => kept_most(check, node, (type_, &opened), (&taken, given))?,
            };
            let differ = differing(check, type_, &opened, held.type_)?;
            if check.meetings[meeting].crossing.is_some() {
                check.meetings.change(meeting, |meeting| {
                    let opened = &mut meeting.crossing.as_mut().unwrap()[at].opened;
                    let length = opened.len();
                    opened.extend(differ);
                    ((), Change::OpenedGrew { at, length })
                });
            }
            answers[at] = Some(held);
        }
    }
    let answers: Vec<Held> = answers.into_iter().flatten().collect();
    // A token this end leaves that nothing asked crosses on no path.
    for (_, held) in left(check, given)? {
        let taken = answers
            .iter()
            .any(|answer| answer.local == held.local && answer.path == held.path);
        if !taken {
            return Err(tokens_differ(
                check,
                node,
                "this path leaves a token the first path of the `match` does not: use it, or leave it on every path",
            ));
        }
    }
    Ok(answers)
}

/// Whether the request of a token that crosses, its opened parts open,
/// is at an address and fixes its part (`luminus_checker_tokens`,
/// `part_fixed_at_address`), read on the request made and given up.
fn place_fixed(
    check: &mut Walking<'_>,
    node: Node,
    (type_, opened): (Value, &[Vec<u32>]),
) -> Stopping<bool> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let (asked, _) = open_arguments(check, node, type_, opened)?;
        let fixed = luminus_checker_tokens::part_fixed_at_address(check, asked)?;
        Ok(Tried::<(), bool>::GivenUp(fixed))
    })?;
    Ok(match tried {
        Tried::GivenUp(fixed) => fixed,
        Tried::Kept(()) => false,
    })
}

/// The tokens an end leaves: those live there, but what its value holds.
pub(crate) fn left(
    check: &mut Walking<'_>,
    given: Option<luminus_rules::Local>,
) -> Stopping<Vec<(usize, Held)>> {
    let mut live = luminus_checker_asking::unify::live_held(check)?;
    live.retain(|(_, held)| Some(held.local) != given);
    Ok(live)
}

/// A token of the scope at a local and a path, where no use spent it.
fn live_as(
    check: &mut Walking<'_>,
    local: luminus_rules::Local,
    path: &[u32],
) -> Stopping<Option<Held>> {
    Ok(luminus_checker_asking::unify::live_held(check)?
        .into_iter()
        .map(|(_, held)| held)
        .find(|held| held.local == local && held.path == path))
}

/// The search asked for a token of `type_` with the arguments that hold
/// an opened part open: the token, after its moves, or none where none
/// answers, with nothing written. The end's value holds what it gives,
/// and answers nothing; a token that answered a request of the end
/// before it answers it no more, as in a call.
// tidy(forces_wait paths_meet): what crosses an end of a meeting is asked where paths meet
fn request(
    check: &mut Walking<'_>,
    node: Node,
    (type_, opened): (Value, &[Vec<u32>]),
    (answered, given): (&[Held], Option<luminus_rules::Local>),
) -> Stopping<Option<Held>> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let (asked, holes) = open_arguments(check, node, type_, opened)?;
        let Some(held) = luminus_checker_tokens::answer(
            check,
            (node, luminus_checker_tokens::stages::Boundary::paths_meet()),
            asked,
            (given, answered),
        )?
        else {
            return Ok(Tried::GivenUp(()));
        };
        // An argument held open stands for what the answer has there,
        // which the search's comparison may leave waiting, as on a part
        // of a loop's head not decided yet: nothing else fixes it.
        if !holes.is_empty() {
            let theirs = arguments(check, held.type_)?.unwrap_or_default();
            for (unknown, at) in holes {
                if check.writer().solution(unknown).is_none()
                    && let Some(&value) = theirs.get(at)
                {
                    check.solve_to(unknown, value, None)?.refused_as_none()?;
                }
            }
        }
        Ok(Tried::Kept(held))
    })?;
    Ok(match tried {
        Tried::Kept(held) => Some(held),
        Tried::GivenUp(()) => None,
    })
}

/// A token type with each argument that holds an opened part an unknown
/// of the type of its binder, with those unknowns and their places.
fn open_arguments(
    check: &mut Walking<'_>,
    node: Node,
    type_: Value,
    opened: &[Vec<u32>],
) -> Stopping<(Value, Vec<(Unknown, usize)>)> {
    let Some(mut values) = arguments(check, type_)? else {
        return Ok((type_, Vec::new()));
    };
    let mut holes = Vec::new();
    let types = argument_types(check, type_, &values)?;
    for (at, value) in values.iter_mut().enumerate() {
        if opened.iter().any(|path| path.first() == Some(&(at as u32))) {
            let Some(&binder) = types.get(at) else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            let typed = check.written_typed(binder)?;
            let expected = check.as_expected(&typed)?;
            let (unknown, hole) = luminus_checker_asking::unify::unknown_at(
                check,
                expected,
                at_node(node),
                luminus_checker_state::unknowns::Purpose::Made,
            )?;
            *value = check.value(&hole)?;
            holes.push((unknown, at));
        }
    }
    if holes.is_empty() {
        return Ok((type_, holes));
    }
    Ok((
        check.with_arguments(type_, &values)?.unwrap_or(type_),
        holes,
    ))
}

/// Where no token answers a request, the token of its former that keeps
/// the most of it (`keeping_most`). LUS4023 where none is of the former,
/// or none keeps the most.
fn kept_most(
    check: &mut Walking<'_>,
    node: Node,
    (type_, opened): (Value, &[Vec<u32>]),
    (answered, given): (&[Held], Option<luminus_rules::Local>),
) -> Stopping<Held> {
    match most(check, (type_, opened), (answered, given))? {
        Most::One(held) => Ok(held),
        Most::None => Err(missing(check, node)),
        Most::Several => Err(tokens_differ(
            check,
            node,
            "two tokens here could be the one the first path of the `match` leaves, and neither keeps more of it: use one before the end",
        )),
    }
}

/// LUS4023 at a meeting, in these words: none where a part of the
/// statement failed, which was taken back with the tokens it would leave
/// and take, so what the paths leave may rest on it (`a_part_failed`).
fn tokens_differ(check: &mut Walking<'_>, node: Node, words: &'static str) -> Stop {
    if luminus_checker_state::unknowns::a_part_failed(
        check,
        luminus_checker_state::unknowns::Asked::WherePathsMeet,
    ) {
        return Stop::Reported;
    }
    check.state.error_found_by(
        Code::TokensDifferWherePathsMeet,
        "syntax.md#where-paths-meet",
        at_node(node),
        Message::new(words),
    )
}

/// The error of a token the first end leaves that this one has none of.
fn missing(check: &mut Walking<'_>, node: Node) -> Stop {
    tokens_differ(
        check,
        node,
        "the first path of the `match` leaves a token this one does not: leave it here too, or use it on that path",
    )
}

/// The error of a token whose type names what only its branch has.
fn stays_in_branch(check: &mut Walking<'_>, node: Node) -> Stop {
    tokens_differ(
        check,
        node,
        "a token here has a type that names what only this branch has: give it in the value of the branch",
    )
}

/// The parts of a value that name a local of the scope from `depth` on,
/// as deep as the value is a head called on arguments.
fn inside(
    check: &mut Walking<'_>,
    value: Value,
    depth: usize,
    path: Vec<u32>,
    found: &mut Vec<Vec<u32>>,
) -> Stopping<()> {
    if !names_inside(check, value, depth)? {
        return Ok(());
    }
    match arguments(check, value)? {
        Some(arguments) if !arguments.is_empty() => {
            for (at, argument) in arguments.into_iter().enumerate() {
                let mut deeper = path.clone();
                deeper.push(at as u32);
                check.nested(|check| inside(check, argument, depth, deeper, found))?;
            }
        }
        _ => found.push(path),
    }
    Ok(())
}

/// Whether a value names a local bound in the scope from `depth` on that
/// the scope outside cannot read. A name bound to a value is that value
/// (`language/syntax.md`, Blocks), and the writer writes one out of scope
/// as its value (`luminus_typing`, `quote.rs`): so a local of the meeting
/// bound to a value is read through, and only a variable, a local with
/// no value, is what only the path has. O(the values read through), each
/// local once.
fn names_inside(check: &mut Walking<'_>, value: Value, depth: usize) -> Stopping<bool> {
    let mut read = vec![value];
    let mut seen: luminus_structures::Set<luminus_rules::Local> =
        luminus_structures::Set::default();
    while let Some(value) = read.pop() {
        for local in check.locals_named(value)? {
            let run = &check.below.state;
            let level = run
                .locals()
                .get(&local)
                .map(|&binder| run.binders()[binder as usize].level as usize);
            if !level.is_some_and(|level| level >= depth) || !seen.insert(local) {
                continue;
            }
            match check.local_value(local) {
                Some(bound_to) => read.push(bound_to),
                None => return Ok(true),
            }
        }
    }
    Ok(false)
}

/// The part of a value at a path, and the type of its binder there.
pub(crate) fn part_at(
    check: &mut Walking<'_>,
    value: Value,
    path: &[u32],
) -> Stopping<Option<(Value, Value)>> {
    let mut at = value;
    let mut type_ = None;
    for &step in path {
        let Some(values) = arguments(check, at)? else {
            return Ok(None);
        };
        let types = argument_types(check, at, &values)?;
        let (Some(&next), Some(&of)) = (values.get(step as usize), types.get(step as usize)) else {
            return Ok(None);
        };
        (at, type_) = (next, Some(of));
    }
    Ok(type_.map(|type_| (at, type_)))
}

/// The type of a token that crosses with each opened part of it written
/// as `value`: the argument at its path is `value`, and the index at a log
/// is the start joined with `value`.
fn written_open(
    check: &mut Walking<'_>,
    (meeting, at): (usize, usize),
    type_: Value,
    parts: &[(&Opening, Value)],
) -> Stopping<Value> {
    let mut paths: Vec<(Vec<u32>, Value)> = Vec::with_capacity(parts.len());
    for &(part, value) in parts {
        paths.push(match part {
            Opening::Argument(path) => (path.clone(), value),
            Opening::Entries(log) => {
                let Logged { log, start } =
                    check.meetings[meeting].crossing.as_ref().unwrap()[at].logs[*log];
                let index = luminus_checker_asking::log_entries::joined(check, &log, start, value)?;
                (vec![log.position as u32], index)
            }
        });
    }
    let paths: Vec<(&[u32], Value)> = paths
        .iter()
        .map(|(path, value)| (path.as_slice(), *value))
        .collect();
    replaced(check, type_, &paths)
}

/// A value with the part at each path replaced.
fn replaced(check: &mut Walking<'_>, value: Value, parts: &[(&[u32], Value)]) -> Stopping<Value> {
    if let Some((_, whole)) = parts.iter().find(|(path, _)| path.is_empty()) {
        return Ok(*whole);
    }
    if parts.is_empty() {
        return Ok(value);
    }
    let Some(mut values) = arguments(check, value)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    for (at, argument) in values.iter_mut().enumerate() {
        let below: Vec<(&[u32], Value)> = parts
            .iter()
            .filter(|(path, _)| path.first() == Some(&(at as u32)))
            .map(|(path, part)| (&path[1..], *part))
            .collect();
        if !below.is_empty() {
            *argument = check.nested(|check| replaced(check, *argument, &below))?;
        }
    }
    Ok(check
        .with_arguments(value, &values)?
        .ok_or(luminus_rules::Wrong::malformed())?)
}

/// The value of an opened part at an end: the part of its answer's type
/// at the path, or of the type the crossing was fixed at, where the two
/// were one there; or what the end added to the start of a log. LUS2001
/// where its index does not hold the start under what it added: a log
/// only grows.
fn opened_at(
    check: &mut Walking<'_>,
    meeting: usize,
    end: usize,
    (crossing, part): (usize, &Opening),
) -> Stopping<Value> {
    let End::Reached(reached) = &check.meetings[meeting].ends[end] else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let held = reached.answers[crossing].type_;
    let path = match part {
        Opening::Argument(path) => path,
        Opening::Entries(log) => {
            if let Some(taken) = &reached.entries[crossing][*log] {
                return Ok(taken.entry);
            }
            let node = reached.node;
            let Logged { log, start } =
                check.meetings[meeting].crossing.as_ref().unwrap()[crossing].logs[*log];
            let index =
                part_at(check, held, &[log.position as u32])?.map_or(held, |(index, _)| index);
            let at = at_node(node);
            return Err(luminus_checker_asking::log_entries::not_held(
                check,
                at,
                (index, start),
            ));
        }
    };
    if let Some((value, _)) = part_at(check, held, path)? {
        return Ok(value);
    }
    let fixed = check.meetings[meeting].crossing.as_ref().unwrap()[crossing].type_;
    part_at(check, fixed, path)?
        .map(|(value, _)| value)
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// The type of an opened part: of the argument at its path in the type the
/// crossing was fixed at, or of the index of its log.
fn opened_type(
    check: &mut Walking<'_>,
    meeting: usize,
    (crossing, part): (usize, &Opening),
) -> Stopping<Option<Value>> {
    let at = &check.meetings[meeting].crossing.as_ref().unwrap()[crossing];
    match part {
        Opening::Argument(path) => {
            let fixed = at.type_;
            Ok(part_at(check, fixed, path)?.map(|(_, type_)| type_))
        }
        Opening::Entries(log) => Ok(Some(at.logs[*log].log.of)),
    }
}

/// What opens of a token that crosses, once every end is walked: each
/// argument it opened, but where one is under a log with a start, which
/// opens as the entries each end added to the start, every end reached
/// holding it (`opened_at`).
fn openings(check: &mut Walking<'_>, meeting: usize, at: usize) -> Stopping<Vec<Opening>> {
    let (opened, logs) = {
        let crossing = &check.meetings[meeting].crossing.as_ref().unwrap()[at];
        (crossing.opened.clone(), crossing.logs.clone())
    };
    let mut openings = Vec::with_capacity(opened.len());
    let mut entries = Vec::new();
    for path in opened {
        match logs
            .iter()
            .position(|logged| path.first() == Some(&(logged.log.position as u32)))
        {
            Some(log) if !entries.contains(&log) => entries.push(log),
            Some(_) => {}
            None => openings.push(Opening::Argument(path)),
        }
    }
    let ends = check.meetings[meeting].ends.len();
    for log in entries {
        let part = Opening::Entries(log);
        for end in 0..ends {
            if check.meetings[meeting].ends[end].answers().is_some() {
                opened_at(check, meeting, end, (at, &part))?;
            }
        }
        openings.push(part);
    }
    Ok(openings)
}

/// Decides the meeting once every end is walked: which tokens cross, the
/// parts that are one, and the result, which each end then gives. The
/// answer says whether the result is a tuple, to open in front.
// tidy(decides converts_with_parts_open): the opened parts of a meeting that are one field
// tidy(waits escape_waits): where the solution of a part cannot be written, the two are compared,
// which waits where it must
pub(crate) fn decide(check: &mut Walking<'_>, node: Node, meeting: usize) -> Stopping<bool> {
    if let Some(decided) = check.meetings[meeting].decided.as_ref() {
        return Ok(decided.tuple);
    }
    let (count, ends) = {
        let meeting = &check.meetings[meeting];
        (
            meeting.crossing.as_ref().map_or(0, Vec::len),
            meeting.ends.len(),
        )
    };
    // What opens is read again now that every end is walked, the ends in
    // the order walked: a part that names a local of the meeting, then
    // each part an end's answer differs at. What the walk opened so far
    // served its requests only: a part of a loop's head that an end held
    // named the body's binders then, and is decided only once the body
    // is (`luminus_checker_asking`, `heads.rs`).
    let depth = check.meetings[meeting].depth;
    for at in 0..count {
        let type_ = check.meetings[meeting].crossing.as_ref().unwrap()[at].type_;
        let mut opened = Vec::new();
        if let Some(arguments) = arguments(check, type_)? {
            for (position, argument) in arguments.into_iter().enumerate() {
                inside(check, argument, depth, vec![position as u32], &mut opened)?;
            }
        }
        for end in 0..ends {
            let Some(answer) = check.meetings[meeting].ends[end]
                .answers()
                .map(|answers| answers[at].type_)
            else {
                continue;
            };
            let differ = differing(check, type_, &opened, answer)?;
            opened.extend(differ);
        }
        if check.meetings[meeting].crossing.is_some() {
            check.meetings.change(meeting, |meeting| {
                let crossing = &mut meeting.crossing.as_mut().unwrap()[at];
                let before = std::mem::replace(&mut crossing.opened, opened);
                ((), Change::Opened { at, before })
            });
        }
    }
    // An outside token every end left as it was does not cross.
    let mut crosses = Vec::with_capacity(count);
    for at in 0..count {
        let crossing = &check.meetings[meeting].crossing.as_ref().unwrap()[at];
        let stays = crossing.outside.as_ref().is_some_and(|(local, path)| {
            check.meetings[meeting]
                .ends
                .iter()
                .filter_map(End::answers)
                .all(|answers| answers[at].local == *local && answers[at].path == *path)
        });
        if !stays {
            crosses.push(at);
        }
    }
    // Opened parts that hold one value at every end are one.
    let mut shared: Vec<Opened> = Vec::new();
    for &at in &crosses {
        let opened = openings(check, meeting, at)?;
        for path in opened {
            let mut joined = None;
            'groups: for (group, members) in shared.iter().enumerate() {
                let (other, other_path) = members[0].clone();
                for end in 0..ends {
                    if check.meetings[meeting].ends[end].answers().is_none() {
                        continue;
                    }
                    let mine = opened_at(check, meeting, end, (at, &path))?;
                    let theirs = opened_at(check, meeting, end, (other, &other_path))?;
                    if !check.converts_with_parts_open(mine, theirs)? {
                        continue 'groups;
                    }
                }
                joined = Some(group);
                break;
            }
            match joined {
                Some(group) => shared[group].push((at, path)),
                None => shared.push(vec![(at, path)]),
            }
        }
    }
    // A part a `match` on a variable leaves different is the `match` of
    // the variable over what each end leaves.
    let mut read = Vec::new();
    let mut erased = Vec::with_capacity(shared.len());
    for members in shared {
        match read_back(check, (node, meeting), &members[0])? {
            Some(value) => read.push((members, value)),
            None => erased.push(members),
        }
    }
    let shared = erased;
    // A meeting no end of which a value reaches is reached by no value:
    // what follows it holds the `Empty` its ends give, where that is new,
    // an end refuted by the contradiction, and its start was not known so
    // already. An end the rules read as ended says so itself.
    let ended = &check.meetings[meeting].ends;
    let unreached = !check.meetings[meeting].begun_unreached
        && !check.meetings[meeting].read_early
        && ended.iter().any(|end| matches!(end, End::Refuted))
        && ended.iter().all(|end| end.answers().is_none());
    let tuple = !crosses.is_empty()
        || unreached
        || !check.meetings[meeting].written.is_empty()
        || !check.meetings[meeting].handed.is_empty();
    let decided = Decided {
        crosses,
        shared,
        read,
        tuple,
        unreached,
    };
    check.meetings.change(meeting, |at| {
        ((), Change::Decided(at.decided.replace(decided)))
    });
    let result = check.meetings[meeting].result;
    let decided = match tuple {
        true => {
            let typed = result_type(check, meeting)?;
            check.value(&typed)?
        }
        false => check.meetings[meeting].value.type_(),
    };
    // The result of each join point is that type read under its binders.
    let inner = check.meetings.change(meeting, |at| {
        let inner = std::mem::take(&mut at.inner);
        (inner.clone(), Change::Inner(inner))
    });
    for one in inner {
        luminus_checker_state::checker::where_entry_stands(
            check,
            (one.unknown, luminus_checker_state::checker::Parts::Kept),
            |check| {
                let typed = one.rebinding.written(check, decided, one.level, one.open)?;
                let fitted = check.fill_unknown(one.unknown, typed)?;
                luminus_checker_asking::unify::fitted_at(check, fitted, at_node(node))
            },
        )??;
    }
    // The result is that type, not one it fits: it is solved to it.
    match check.waits_on(result.type_())? {
        Some(unknown) => match check.solve_to(unknown, decided, None)? {
            Ok(()) => {}
            // Where the solution cannot be written, the two are compared,
            // which waits where it must.
            Err(luminus_rules::Escape::Waits(_))
            | Err(
                luminus_rules::Escape::OutOfScope
                | luminus_rules::Escape::Occurs
                | luminus_rules::Escape::OtherType,
            ) => {
                luminus_checker_asking::woken::fits(check, decided, result.type_(), at_node(node))?;
            }
            Err(luminus_rules::Escape::Wrong(wrong)) => return Err(wrong.into()),
        },
        None => luminus_checker_asking::woken::fits(check, decided, result.type_(), at_node(node))?,
    }
    crate::walk::steps::drain(check)?;
    Ok(tuple)
}

/// The tuple type of the result: the written names at their types, the
/// value, the opened parts, erased, then the tokens that cross at their
/// types over those parts.
fn result_type(check: &mut Walking<'_>, meeting: usize) -> Stopping<Typed> {
    let (written, handed, value, shared, crosses, read, unreached) = {
        let meeting = &check.meetings[meeting];
        let decided = meeting.decided.as_ref().unwrap();
        (
            meeting.written.clone(),
            meeting.handed.clone(),
            meeting.value.type_(),
            decided.shared.clone(),
            decided.crosses.clone(),
            decided.read.clone(),
            decided.unreached,
        )
    };
    let mut fields: Vec<(Option<&str>, Value, Option<luminus_rules::terms::Class>)> = Vec::new();
    for name in &written {
        fields.push((
            Some(*name),
            crate::writes::type_of(check, name)?,
            crate::writes::mark_of(check, name),
        ));
    }
    fields.push((Some("value"), value, None));
    for &one in &handed {
        let local = luminus_checker_asking::heads::standing(check, one)?;
        let mark = check.state.mark_of_local(local);
        fields.push((one.name, check.local_type(local), mark));
    }
    for members in &shared {
        let (at, part) = &members[0];
        let Some(type_) = opened_type(check, meeting, (*at, part))? else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        fields.push((None, type_, Some(luminus_rules::terms::Class::Ghost)));
    }
    if unreached {
        let empty = luminus_checker_asking::library::library_value(
            check,
            luminus_names::role_table::Role::Empty,
            &[],
        )?
        .ok_or(luminus_rules::Wrong::malformed())?;
        fields.push((None, empty, Some(luminus_rules::terms::Class::Ghost)));
    }
    let first = fields.len();
    let depth = check.state.scope().len();
    // The fields are named by their levels in the writer
    // (`writes::WriterLevel`).
    let level = luminus_checker_asking::heads::WriterLevel::now(check);
    let rebinding = luminus_checker_asking::heads::Rebinding::of(check, &written, true, &handed)?;
    // The opened parts are binders of the tuple type, entered in the scope
    // after the written names, the value and what is handed.
    let opened_from = depth + written.len() + 1 + handed.len();
    luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        first + crosses.len(),
        |check, position, _| {
            let (name, type_, mark) = match position.checked_sub(first) {
                Some(index) => {
                    let at = crosses[index];
                    let crossing_type =
                        check.meetings[meeting].crossing.as_ref().unwrap()[at].type_;
                    let mut replacing: Vec<(&Opening, Value)> = Vec::new();
                    for (group, members) in shared.iter().enumerate() {
                        for (of, part) in members {
                            if *of == at {
                                let value = check.state.scope()[opened_from + group].local.into();
                                replacing.push((part, value));
                            }
                        }
                    }
                    for (members, value) in &read {
                        for (of, part) in members {
                            if *of == at {
                                replacing.push((part, *value));
                            }
                        }
                    }
                    let type_ = written_open(check, (meeting, at), crossing_type, &replacing)?;
                    let mark = check.meetings[meeting]
                        .ends
                        .iter()
                        .filter_map(End::answers)
                        .next()
                        .and_then(|answers| {
                            let held = &answers[at];
                            held.path
                                .is_empty()
                                .then(|| check.state.mark_of_local(held.local))?
                        });
                    (None, type_, mark)
                }
                None => fields[position],
            };
            let type_ = rebinding.written(check, type_, level, position)?;
            let name = name.map(|name| check.rules.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.state.enter(None, local),
    )
}

/// What an end gives once its meeting is decided, where it stood: its
/// value alone, or the tuple of the current values of the names written,
/// its value, the opened parts as they are on its path, and the tokens
/// that cross.
pub(crate) fn give<'s>(
    check: &mut Walking<'s>,
    node: Node,
    given: Given,
    expected: Expected,
) -> Stopping<Typed> {
    let Given {
        meeting,
        end,
        value,
    } = given;
    let (written, handed, shared, read, crosses, tuple) = {
        let meeting = &check.meetings[meeting];
        let decided = meeting
            .decided
            .as_ref()
            .ok_or(luminus_rules::Wrong::malformed())?;
        (
            meeting.written.clone(),
            meeting.handed.clone(),
            decided.shared.clone(),
            decided.read.clone(),
            decided.crosses.clone(),
            decided.tuple,
        )
    };
    // An end no value reaches gives what a body with no value gives where
    // the path has ended: the refutation of what can never be built, at
    // the type of the tuple (`language/syntax.md`, `match`, A branch that
    // contradicts).
    match check.meetings[meeting].ends[end] {
        // One whose hypotheses contradict gave it where it stood (`met`).
        End::Refuted => return Err(luminus_rules::Wrong::malformed().into()),
        // Its value was walked as a part where no tuple was asked of an
        // end no value reaches: the refutation stands in its place.
        End::Ended if tuple => {
            if let EndValue::Part(part) = value {
                check.given_up(part);
            }
            return refuted(check, node, expected);
        }
        End::Ended | End::Reached(_) => {}
    }
    let value = match value {
        EndValue::Named(local) => local,
        EndValue::Part(part) if !tuple => {
            return luminus_checker_tokens::checked::checked(check, node, part, expected);
        }
        EndValue::Part(_) => return Err(luminus_rules::Wrong::malformed().into()),
    };
    if !tuple {
        let typed = check.variable(Fresh::NEW, value)?;
        return luminus_checker_tokens::checked::checked(check, node, typed, expected);
    }
    let mut opened = Vec::with_capacity(shared.len());
    for members in &shared {
        let (at, path) = &members[0];
        opened.push(opened_at(check, meeting, end, (*at, path))?);
    }
    // The opened parts read back are given nothing, but a token whose log
    // they hold is cast to them all the same.
    let opened_parts: Vec<(usize, Opening)> = shared
        .iter()
        .flatten()
        .chain(read.iter().flat_map(|(members, _)| members))
        .cloned()
        .collect();
    for (at, part) in &opened_parts {
        if matches!(part, Opening::Entries(_)) {
            opened_at(check, meeting, end, (*at, part))?;
        }
    }
    let tokens: Vec<(Held, Vec<luminus_checker_asking::heads::Along>)> =
        match &check.meetings[meeting].ends[end] {
            End::Reached(reached) => crosses
                .iter()
                .map(|&at| {
                    (
                        reached.answers[at].clone(),
                        entries_cast(reached, &opened_parts, at),
                    )
                })
                .collect(),
            End::Ended | End::Refuted => Vec::new(),
        };
    let count = written.len() + 1 + handed.len() + opened.len() + tokens.len();
    luminus_checker_tokens::checked::tupled(check, expected, count, |check, parameter| {
        let position = parameter.position;
        let after = position.saturating_sub(written.len() + 1);
        let part = if position < written.len() {
            crate::writes::current(check, written[position])?
        } else if position == written.len() {
            check.variable(Fresh::NEW, value)?
        } else if let Some(&one) = handed.get(after) {
            crate::loops::join_point::current_standing(check, one.origin)?
        } else if let Some(&part) = opened.get(after - handed.len()) {
            luminus_checker_asking::unify::written_back(check, part, parameter.expected)?
        } else {
            let (held, steps) = &tokens[after - handed.len() - opened.len()];
            let token = luminus_checker_tokens::moves::written(check, held)?;
            luminus_checker_tokens::proof_casts::cast_along(check, node, token, steps)?
        };
        luminus_checker_tokens::checked::checked(check, node, part, parameter.expected)
            .map(luminus_checker_tokens::checked::Answer::from)
    })
}

/// The casts that show the index of the token an end leaves for the
/// crossing `at` is, at each of its logs opened as entries, the start
/// joined with what the end added (`log_entries::taken_off`). Where every
/// step converts there are none.
fn entries_cast(
    reached: &Reached,
    opened: &[(usize, Opening)],
    at: usize,
) -> Vec<luminus_checker_asking::heads::Along> {
    let mut steps = Vec::new();
    for (of, part) in opened {
        if let (true, Opening::Entries(log)) = (*of == at, part)
            && let Some(taken) = &reached.entries[at][*log]
        {
            steps.extend(taken.steps.iter().cloned());
        }
    }
    steps
}

/// The refutation an end no value reaches gives at the type expected,
/// as a body with no value gives it there: a `match` with no branch,
/// after which the path ends (`statements.rs`, `refuted_body`).
pub(crate) fn refuted(check: &mut Walking<'_>, node: Node, expected: Expected) -> Stopping<Typed> {
    match luminus_checker_tokens::called::refuted_body(check, node, expected, true)? {
        Some(typed) => luminus_checker_tokens::checked::checked(check, node, typed, expected),
        None => Err(luminus_checker_tokens::called::no_value(check, node)),
    }
}

/// What the tuple of a decided meeting opens into in front, after the
/// written names and the value: none for each opened part, and for each
/// token that crosses, the local it stands for where it is an outside
/// token read by a name.
pub(crate) fn opened_fields<'s>(
    check: &Walking<'s>,
    meeting: usize,
) -> Vec<Option<luminus_checker_asking::heads::Handed<'s>>> {
    let run = &check.below.state;
    let meeting = &check.meetings[meeting];
    let Some(decided) = meeting.decided.as_ref() else {
        return Vec::new();
    };
    let mut fields: Vec<Option<luminus_checker_asking::heads::Handed<'s>>> =
        meeting.handed.iter().copied().map(Some).collect();
    fields.extend(vec![
        None;
        decided.shared.len() + usize::from(decided.unreached)
    ]);
    for &at in &decided.crosses {
        let crossing = &meeting.crossing.as_ref().unwrap()[at];
        let outside = match &crossing.outside {
            Some((local, path)) if path.is_empty() => Some(*local),
            _ => crossing.origin,
        };
        fields.push(match outside {
            Some(local) => {
                let local = &local;
                let origin = run.origin_of(*local);
                let name = run
                    .locals()
                    .get(local)
                    .map(|&binder| run.binders()[binder as usize].level as usize)
                    .and_then(|level| {
                        let name = run.scope().get(level)?.name?;
                        (run.find_depth(name) == Some(level)).then_some(name)
                    });
                Some(luminus_checker_asking::heads::Handed {
                    origin,
                    name,
                    token: true,
                    cell: false,
                })
            }
            _ => None,
        });
    }
    fields
}

/// Where a part must know its result before its ends are walked, as a
/// `match` written as a `cast` does (`casts.rs`, `transport`): the
/// meeting of the part in work it ends, where no end walked yet fixed
/// that a token crosses, is decided with nothing crossing, and its ends
/// give what any part's do.
pub(crate) fn decided_before(
    check: &mut Walking<'_>,
    node: Node,
    ends: Option<usize>,
) -> Stopping<()> {
    let Some(ends) = ends else {
        return Ok(());
    };
    let Some(meeting) = check.frames.get::<crate::writes::Ends>(ends).meeting() else {
        return Ok(());
    };
    decided_first(check, node, meeting)
}

/// A meeting whose join point takes no value used once: a call of it
/// reads whether it gives one from its result, and nothing crosses, so
/// the meeting is decided before the body of the join point
/// (`loops.rs`, `join_point`; `rows.rs`, a body several leaves take).
/// `join` is the type of the join point.
// tidy(waits stop_waits): a join point whose class waits is read as one that carries nothing used
// once, as before it was read: what a call of it gives is read where it stands
pub(crate) fn decided_unless_carried(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
    join: Value,
) -> Stopping<()> {
    // A join point whose class waits is read as one that carries nothing
    // used once: what a call of it gives is read where it stands.
    match check.takes_or_gives_used_once(join).refused_as_none() {
        Ok(Some(true)) => Ok(()),
        Ok(Some(false) | None) | Err(Stop::Waits(_)) => decided_first(check, node, meeting),
        Err(stop) => Err(stop),
    }
}

/// A meeting read where a call that comes back stands, before every end
/// is walked (`loops.rs`, `comes_back`): what the call gives is read
/// where it stands, so the meeting is decided over the ends walked so
/// far, as for a step that cannot wait, and each end walked after gives
/// its value or its tuple at the result decided (`decided_asked`). Where
/// no end fell through yet, nothing crosses. The answer is whether the
/// result is a tuple.
pub(crate) fn decided_where_read(
    check: &mut Walking<'_>,
    node: Node,
    meeting: usize,
) -> Stopping<bool> {
    check.meetings.change(meeting, |at| {
        (
            (),
            Change::ReadEarly(std::mem::replace(&mut at.read_early, true)),
        )
    });
    if check.meetings[meeting].crossing.is_none() {
        decided_first(check, node, meeting)?;
    }
    decide(check, node, meeting)
}

/// A meeting decided before its ends, with nothing crossing, where no end
/// walked yet fixed that a token crosses.
fn decided_first(check: &mut Walking<'_>, node: Node, meeting: usize) -> Stopping<()> {
    // Where an end walked already fixed that tokens cross, what opens is
    // known only once every end is: it waits. Where it fixed that none
    // does, the result is what it will be.
    let at = &check.meetings[meeting];
    if at.decided.is_some()
        || at
            .crossing
            .as_ref()
            .is_some_and(|crossing| !crossing.is_empty())
    {
        return Ok(());
    }
    check.meetings.change(meeting, |at| {
        ((), Change::Crossing(at.crossing.replace(Vec::new())))
    });
    decide(check, node, meeting).map(|_| ())
}

/// Where the rows read the type expected of a `match`, or of a binding
/// by a pattern, for a scrutinee that is no variable (`rows.rs`): the
/// meeting of the part in work `ends`, which the `match` or the block of
/// the binding ends, at `node`, is decided first where its value names
/// the scrutinee, so that the type read is the one its branches give.
// tidy(waits stop_waits): the type expected is read for the scrutinee as written where the `match`
// is read (`language/syntax.md`, Refinement: its occurrences in the expected type, as written, are
// read as the constructor): what is not known yet holds no occurrence of it
pub(crate) fn decided_if_read(
    check: &mut Walking<'_>,
    (node, ends): (Node, Option<usize>),
    scrutinee: Value,
) -> Stopping<()> {
    let Some(ends) = ends else {
        return Ok(());
    };
    let Some(meeting) = check.frames.get::<crate::writes::Ends>(ends).meeting() else {
        return Ok(());
    };
    let value = check.meetings[meeting].value.type_();
    // The type expected is read for the scrutinee as written where the
    // `match` is read (`language/syntax.md`, Refinement): what is not
    // known yet holds no occurrence of it.
    match check.occurs_in(value, scrutinee).refused_as_none() {
        Ok(Some(true)) => {
            check.meetings.change(meeting, |at| {
                (
                    (),
                    Change::Abstracted(std::mem::replace(&mut at.abstracted, true)),
                )
            });
            decided_before(check, node, Some(ends))
        }
        Ok(Some(false) | None) | Err(Stop::Waits(_)) => Ok(()),
        Err(stop) => Err(stop),
    }
}

/// Where the `match` at `node`, whose ends meet, is on a variable: the
/// variable, by which a part its ends leave different is read back
/// (`read_back`). A `match` that ends another part's ends tells nothing.
pub(crate) fn over(check: &mut Walking<'_>, node: Node, variable: luminus_rules::Local) {
    let Some(ends) = crate::writes::ends_at(check, node) else {
        return;
    };
    let Some(meeting) = check.frames.get::<crate::writes::Ends>(ends).meeting() else {
        return;
    };
    let at = &check.meetings[meeting];
    if at.node == node && at.over.is_none() && at.ends.is_empty() {
        check.meetings.change(meeting, |at| {
            at.over = Some((variable, Vec::new()));
            ((), Change::Over)
        });
    }
}

/// The number of the constructor the variable a meeting is over is where
/// the walk stands, where the branches around it say.
fn constructor_here(
    check: &mut Walking<'_>,
    meeting: usize,
) -> Stopping<Option<luminus_rules::terms::ConstructorNumber>> {
    let Some((variable, _)) = check.meetings[meeting]
        .over
        .as_ref()
        .map(|(v, e)| (*v, e.len()))
    else {
        return Ok(None);
    };
    let type_ = check.local_type(variable);
    let Some((former, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let Some((constructor, _)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        Value::Local(variable),
    )?
    else {
        return Ok(None);
    };
    let run = &check.below.state;
    Ok(run
        .constructors(former.block, former.member)
        .and_then(|constructors| {
            luminus_rules::terms::ConstructorNumber::each(constructors.len())
                .zip(constructors)
                .find(|(_, one)| one.member == constructor.member)
        })
        .map(|(number, _)| number))
}

/// A part the ends of a `match` on a variable leave different, as the
/// `match` of the variable over what each end leaves
/// (`language/syntax.md`, `match`, Tokens): each end knows the
/// constructor of the variable, the ends of one constructor leave one
/// value, which names nothing the branch binds, and every constructor
/// that fits has an end. A later `match` on the variable reads it back,
/// since the variable is that constructor in each branch. None where
/// any of this fails: the part is then an erased value with no name.
/// Time: one comparison for each end, and the `match` written.
// tidy(decides converts_with_parts_open): a part read back over a variable where every end agrees
fn read_back(
    check: &mut Walking<'_>,
    (node, meeting): (Node, usize),
    (at, path): &(usize, Opening),
) -> Stopping<Option<Value>> {
    let Some((variable, on)) = check.meetings[meeting].over.clone() else {
        return Ok(None);
    };
    let depth = check.meetings[meeting].depth;
    let mut values: Vec<(luminus_rules::terms::ConstructorNumber, Value)> = Vec::new();
    for (end, number) in on.iter().enumerate() {
        if check.meetings[meeting].ends[end].answers().is_none() {
            continue;
        }
        let Some(number) = *number else {
            return Ok(None);
        };
        let value = opened_at(check, meeting, end, (*at, path))?;
        if names_inside(check, value, depth)? {
            return Ok(None);
        }
        match values.iter().find(|(one, _)| *one == number) {
            Some(&(_, other)) => {
                if !check.converts_with_parts_open(value, other)? {
                    return Ok(None);
                }
            }
            None => values.push((number, value)),
        }
    }
    let Some(type_) = opened_type(check, meeting, (*at, path))? else {
        return Ok(None);
    };
    if names_inside(check, type_, depth)? {
        return Ok(None);
    }
    let of = check.local_type(variable);
    let count = match luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        of,
    )? {
        Some((former, _)) => check
            .state
            .constructors(former.block, former.member)
            .map_or(0, <[_]>::len),
        _ => return Ok(None),
    };
    let environment = check.writer().environment_now();
    let mut branches = Vec::with_capacity(count);
    for number in luminus_rules::terms::ConstructorNumber::each(count) {
        let asked = (of, Value::Local(variable), number, environment);
        let Some(bound) = luminus_rules::Typing::probing(check, asked, |check, probe| {
            luminus_checker_search::cases::case_bound(check, probe)
        })?
        else {
            continue;
        };
        let Some(&(_, value)) = values.iter().find(|(one, _)| *one == number) else {
            return Ok(None);
        };
        let Some(bound) = bound? else {
            return Ok(None);
        };
        branches.push(luminus_rules::ProofCase {
            number,
            fields: bound.fields,
            hypotheses: bound.hypotheses,
            steps: Vec::new(),
            result: luminus_rules::ProofPart::Value(value),
        });
    }
    let typed = check.written_typed(type_)?;
    let expected = check.as_expected(&typed)?;
    let (_, hole) = luminus_checker_asking::unify::unknown_at(
        check,
        expected,
        at_node(node),
        luminus_checker_state::unknowns::Purpose::Made,
    )?;
    let hole = check.value(&hole)?;
    let Some(unknown) = check.waits_on(hole)? else {
        return Ok(None);
    };
    let cases = luminus_rules::ProofPart::Cases {
        scrutinee: variable,
        motive: Box::new(luminus_rules::ProofPart::Value(type_)),
        branches,
        over: None,
    };
    // The value, not the unknown: written in a branch where the variable
    // is that constructor, it is written for it (`luminus_typing`,
    // `quote.rs`, `case_over_variable`).
    match check
        .solve_proof(unknown, &[], &[], &cases)?
        .refused_as_none()?
    {
        Some(()) => Ok(Some(check.force(hole)?)),
        None => Ok(None),
    }
}

/// Whether a decided meeting gives the tuple; a meeting not decided yet
/// is taken to.
pub(crate) fn gives_tuple(check: &Walking<'_>, meeting: usize) -> bool {
    check.meetings[meeting]
        .decided
        .as_ref()
        .is_none_or(|decided| decided.tuple)
}

/// Whether a meeting is decided.
pub(crate) fn is_decided(check: &Walking<'_>, meeting: usize) -> bool {
    check.meetings[meeting].decided.is_some()
}

/// The result of a loop's join point whose result is the meeting's: an
/// unknown under its binders, solved once the meeting is decided to what
/// it decides, written over the binders in place of the locals they
/// stand for (`writes.rs`, `Rebinding`).
pub(crate) fn read_under(
    check: &mut Walking<'_>,
    meeting: usize,
    (unknown, rebinding): (Unknown, luminus_checker_asking::heads::Rebinding),
    (level, open): (luminus_checker_asking::heads::WriterLevel, usize),
) {
    let inner = Inner {
        unknown,
        rebinding,
        level,
        open,
    };
    check.meetings.change(meeting, |at| {
        at.inner.push(inner);
        ((), Change::InnerPushed)
    });
}
