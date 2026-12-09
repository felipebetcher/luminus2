//! A meeting: a `match` whose ends meet, begun (`begin`), and each end met
//! once its value is walked (`end`, `met`).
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
//! refutation of what the branch cannot hold (`block.rs`,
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
//! Time: at each end, O(the tokens of the scope) to read what is live.

use crate::meetings::crossing::{answered, entries_left, fixed};
use crate::meetings::decision::{give, refuted};
use crate::meetings::read_back::constructor_here;
use crate::walk::root::Walking;
use crate::walk::root::lend;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::token_requests::Held;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Reading as _, Stopping, Tried, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::waited::{AnswerOrWait, Waited};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::view::Tokens;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::terms::Unknown;
use luminus_rules::{Expected, Fresh, Typed, Value};

/// A `match` whose ends meet, in work or decided.
pub(crate) struct Meeting<'s> {
    /// The result of the `match`, an unknown type until every end is
    /// walked.
    pub(super) result: Expected,
    /// How deep the scope was where the `match` began: a local bound
    /// since is its own.
    pub(super) depth: usize,
    /// The names it writes that are read after it.
    pub(super) written: Vec<&'s str>,
    /// The values used once a loop carries that are read after it by a
    /// name and are no tokens: each comes back by that name.
    pub(super) handed: Vec<luminus_checker_asking::heads::Handed<'s>>,
    /// The type of its value, as the `match` was asked it.
    pub(super) value: Expected,
    /// The tokens live where its paths began whose former declares a
    /// log: where each log of a token that crosses starts (`Logged`).
    /// None until its paths begin, where the rows of a `match` have taken
    /// its scrutinee (`paths_begin`).
    pub(super) starts: Option<Vec<Held>>,
    /// What crosses, fixed by the first end that falls through.
    pub(super) crossing: Option<Vec<Crossing>>,
    /// For each end, in the order walked, the token that answers each
    /// that crosses there, or why no value reaches it, where it is asked
    /// nothing.
    pub(super) ends: Vec<End>,
    pub(super) decided: Option<Decided>,
    /// The result of each loop's join point whose result is this one's,
    /// an unknown under its binders, with the locals they stand for and
    /// where they begin.
    pub(super) inner: Vec<Inner>,
    /// The node of the part whose ends meet.
    pub(super) node: Node,
    /// Where it is a `match` on a variable, the variable, and for each
    /// end, in the order walked, the number of the constructor the
    /// variable is there, none where the end knows of none.
    pub(super) over: Option<(
        luminus_rules::Local,
        Vec<Option<luminus_rules::terms::ConstructorNumber>>,
    )>,
    /// Whether no value reached where it began: a branch of a constructor
    /// that does not fit stood around it, or a value of a type no
    /// constructor of which can be built was in scope. What follows it
    /// reads that as its start did, and it adds no `Empty` of its own.
    pub(super) begun_unreached: bool,
    /// Whether it was decided where a call read it, before every end was
    /// walked (`decided_where_read`): an end after may be reached, so it
    /// gives no `Empty`.
    pub(super) read_early: bool,
    /// Whether the rows read its value over a scrutinee they abstract
    /// (`decided_if_read`): an end then reads it at the motive at the
    /// constructor of its branch, which no refinement gives.
    pub(super) abstracted: bool,
    /// How many heads of loops had begun where it began: a part of one
    /// begun since, which waits, is decided before it, so an end that
    /// waits on such a part waits for it (`met`).
    pub(super) heads_before: usize,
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
    /// Its paths began.
    Began,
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
            Self::Began => meeting.starts = None,
        }
    }
}

/// The result of a loop's join point, read under its binders.
#[derive(Clone)]
pub(crate) struct Inner {
    pub(super) unknown: Unknown,
    pub(super) rebinding: luminus_checker_asking::heads::Rebinding,
    pub(super) level: luminus_checker_asking::heads::WriterLevel,
    pub(super) open: usize,
}

/// A token that crosses: the outside token the first end left unspent,
/// where it is one, its type at that end, and the parts of that type
/// opened, each by the positions of the arguments on the way down from
/// the top.
pub(crate) struct Crossing {
    pub(super) outside: Option<(luminus_rules::Local, Vec<u32>)>,
    /// The outside local it is or stands for, by which it is named after.
    pub(super) origin: Option<luminus_rules::Local>,
    pub(super) type_: Value,
    /// While the ends are walked, the parts opened so far, which the
    /// requests of the next end hold open; from the decision on, what
    /// opens, read again over every end.
    pub(super) opened: Vec<Vec<u32>>,
    /// The logs of its former that have a start where the meeting began.
    pub(super) logs: Vec<Logged>,
}

/// A log of a token that crosses, with where it starts: the index there
/// of the token of its former live where the meeting began.
#[derive(Clone, Copy)]
pub(super) struct Logged {
    pub(super) log: luminus_checker_asking::log_entries::Log,
    pub(super) start: Value,
}

/// A part of a token's type opened where paths meet.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Opening {
    /// The argument at the path, by the positions of the arguments on the
    /// way down from the top.
    Argument(Vec<u32>),
    /// The entries each end added to the start of the log of this place
    /// among the crossing's `logs`: the index there is `join(start, it)`.
    Entries(usize),
}

/// An opened part: the crossings, and the part of each, it stands for.
pub(super) type Opened = Vec<(usize, Opening)>;

/// What the meeting decided.
pub(crate) struct Decided {
    /// The crossings that cross, by their places.
    pub(super) crosses: Vec<usize>,
    /// The opened parts, each one erased field of the tuple: for each,
    /// the crossings and parts it stands for.
    pub(super) shared: Vec<Opened>,
    /// The opened parts that are the `match` of the variable over what
    /// each end leaves, with that value: no field of the tuple.
    pub(super) read: Vec<(Opened, Value)>,
    /// The parts that are, at every end, the token that leaves there for
    /// a crossing before theirs: each crossing, its part, and the place
    /// among `crosses` of the token it names. No field of the tuple: the
    /// type of the crossing names that token's field (`language/syntax.md`,
    /// Where paths meet, Parts that differ).
    pub(super) tokens: Vec<(usize, Opening, usize)>,
    /// Whether the result is the tuple, or the value alone.
    pub(super) tuple: bool,
    /// Whether no end is reached by a value: the tuple then holds, after
    /// the opened parts, an erased value of `Empty`, which each end gives
    /// by its refutation, so what follows the meeting stands where the
    /// hypotheses contradict.
    pub(super) unreached: bool,
}

/// An end of a meeting as it was met.
pub(super) enum End {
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
pub(super) struct Reached {
    /// The token that answers each that crosses.
    pub(super) answers: Vec<Held>,
    /// For each that crosses, for each of its `logs`, what its answer's
    /// index added to the start, none where it does not hold the start so.
    pub(super) entries: Vec<Vec<Option<luminus_checker_asking::log_entries::Taken>>>,
    pub(super) node: Node,
}

impl End {
    /// The tokens that answer what crosses, where a value reaches it.
    pub(super) fn answers(&self) -> Option<&Vec<Held>> {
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
    pub(super) meeting: usize,
    pub(super) end: usize,
    pub(super) value: EndValue,
}

/// The value of an end: the name of the statement it was bound as, or the
/// part as walked, which the end gives as it is.
pub(super) enum EndValue {
    Named(luminus_rules::Local),
    Part(Typed),
}

/// Where the paths of a part whose ends meet begin
/// (`language/syntax.md`, `match`, The scrutinee): where the part
/// begins, or, for a `match`, where its rows have taken its scrutinee,
/// a statement of its own before its paths. Its uses count where the
/// rows take it, and an opening of a record uses nothing of it
/// (`luminus_rules`, `paths.rs`, `opening_uses`), so what is live there
/// is known once they have.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Begins {
    Here,
    WhereTheRowsTake,
}

/// A `match` whose ends meet begins: its result, an unknown type, and its
/// place among `Walking::meetings`. Its paths begin as `begins`
/// says.
pub(crate) fn begin<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (written, handed): (Vec<&'s str>, Vec<luminus_checker_asking::heads::Handed<'s>>),
    (value, begins): (Expected, Begins),
) -> Stopping<(usize, Expected)> {
    let result = crate::walk::entries::unknown_expected(check.checker(), node)?;
    let depth = check.checker.scope.entries().len();
    let begun_unreached = check.tokens.is_unreached()
        || luminus_checker_asking::unify::never_built_here(&mut check.asking())?.is_some();
    check.meetings.push(Meeting {
        begun_unreached,
        starts: None,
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
        heads_before: check.asking.heads().len(),
    });
    let meeting = check.meetings.len() - 1;
    if begins == Begins::Here {
        paths_begin(check, meeting)?;
    }
    Ok((meeting, result))
}

/// The paths of a meeting begin where the walk stands, once: what each
/// log of a token that crosses starts from is read there, of the tokens
/// live whose former declares a log (`language/syntax.md`, Where paths
/// meet, Logs). A request on the path that waits and claims one of them
/// is pressed first (`pressed_where_claimed`), so its moves, which stand
/// in front of its statement, are taken before the start is read. Kept
/// for the first end, which reads it: no request waits on these tokens
/// after the press, so nothing walked later is placed before this point.
/// Asked again at this point from the first end, the driver of the
/// search would go back over the path walked since (`luminus_rules_use_count`,
/// `search.rs`, `stand`), a read that grows with the path and not with
/// what it reads. O(the tokens of the scope).
pub(crate) fn paths_begin(check: &mut Walking<'_>, meeting: usize) -> Stopping<()> {
    if check.meetings[meeting].starts.is_some() {
        return Ok(());
    }
    let mut starts = logged_live(check)?;
    let places: Vec<(luminus_rules::Local, Vec<u32>)> = starts
        .iter()
        .map(|held| (held.local, held.path.clone()))
        .collect();
    if pressed_where_claimed(check, &places)? {
        starts = logged_live(check)?;
    }
    check.meetings.change(meeting, |at| {
        at.starts = Some(starts);
        ((), Change::Began)
    });
    Ok(())
}

/// The tokens live here whose former declares a log.
fn logged_live(check: &mut Walking<'_>) -> Stopping<Vec<Held>> {
    Ok(
        luminus_checker_asking::unify::live_held_of(&mut check.asking(), |check, _, type_| {
            Ok(!luminus_checker_asking::log_entries::log_positions(check, type_)?.is_empty())
        })?
        .into_iter()
        .map(|(_, held)| held)
        .collect(),
    )
}

/// An end of a `match` whose ends meet: its value made and the scope
/// it leaves closed by the one end of a path (`path_end.rs`, `closed`),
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
    if let Some(tuple) = decided_with_nothing_crossing(&check.meetings, meeting) {
        let asked = decided_asked(check, (ends, meeting), tuple, expected)?;
        let reach = reached(check, node, meeting)?;
        let closed = crate::paths::path_end::closed(check, at, value, |check, _| {
            named_value(check, node, value, asked)
        })?;
        let reach = ended_since(&mut check.tokens(), reach)?;
        if reach == Reach::Refuted {
            return refuted(&mut check.tokens(), node, expected);
        }
        return match tuple {
            true => crate::writes::exit(check, node, ends, closed, expected),
            false => match closed.given() {
                crate::paths::path_end::Given::Named(local) => {
                    let typed = check.typing().variable(Fresh::NEW, local)?;
                    luminus_checker_tokens::call::checked::checked(
                        &mut check.tokens(),
                        node,
                        typed,
                        expected,
                    )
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
fn decided_with_nothing_crossing(
    meetings: &crate::meetings::meeting::Meetings<'_>,
    meeting: usize,
) -> Option<bool> {
    meetings[meeting]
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
    let typed = check.checker.rules.writing().written_typed(here)?;
    Ok(check.typing().as_expected(&typed)?)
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
        let weak = check
            .checker
            .rules
            .converting()
            .weak_head(expected.type_())?;
        let mut telescope = check.typing().open(weak)?;
        for name in written {
            let local = crate::writes::current_local(check, name)?;
            if luminus_checker_asking::unify::give_fitted(
                &mut check.asking(),
                &mut telescope,
                Value::local(local),
            )
            .refused_as_none()?
            .is_none()
            {
                return Ok(Tried::GivenUp(()));
            }
        }
        Ok(Tried::Kept(check.typing().parameter_expected(&telescope)?))
    })?;
    Ok(match tried {
        Tried::Kept(field) => field,
        Tried::GivenUp(()) => asked,
    })
}

/// Whether an end of a meeting gives what is made of its value inside a
/// tuple, or what it holds to a move of the search: where names are
/// written or handed, a token crosses, or a token is live where the end
/// is reached, or may be once the value is walked. It is asked before
/// the value is walked, which it decides how to walk: what crosses a
/// meeting begun inside this one, as a loop's exits, comes back live
/// where its result is opened, which may be where the value reads it,
/// and one not decided yet is decided where it is read. O(the meetings
/// begun since).
fn tuple_asked(check: &mut Walking<'_>, reach: Reach, meeting: usize) -> Stopping<bool> {
    let reached = reach == Reach::Reached;
    let at = &check.meetings[meeting];
    let asks = reached
        && at
            .crossing
            .as_ref()
            .is_some_and(|crossing| !crossing.is_empty());
    let inner_crosses = check.meetings[meeting + 1..].iter().any(|inner| {
        inner
            .decided
            .as_ref()
            .is_none_or(|decided| !decided.crosses.is_empty())
    });
    Ok(!at.written.is_empty()
        || !at.handed.is_empty()
        || asks
        || (reached && inner_crosses)
        || (reached && !luminus_checker_asking::unify::live_held(&mut check.asking())?.is_empty()))
}

/// A `break` of a loop whose exits meet: its value, named where the path
/// closed (`path_end.rs`), or the block's with none, made here.
pub(crate) fn broken<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (ends, meeting): (usize, usize),
    closed: crate::paths::path_end::Closed,
    expected: Expected,
) -> Stopping<Typed> {
    crate::writes::exit_tried(check, node, ends)?;
    let asked = value_asked(check, ends, meeting)?;
    if decided_with_nothing_crossing(&check.meetings, meeting).is_some() {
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
    if !check.tokens.is_unreached() {
        reach_pressed(&mut check.tokens())?;
    }
    if check.tokens.is_unreached()
        || luminus_checker_asking::unify::never_built_here(&mut check.asking())?.is_some()
    {
        return Ok(Reach::Ended);
    }
    let at_stake = check.meetings[meeting]
        .crossing
        .as_ref()
        .is_some_and(|crossing| !crossing.is_empty())
        || !luminus_checker_asking::unify::live_held(&mut check.asking())?.is_empty();
    Ok(
        match at_stake
            && luminus_checker_tokens::search::contradiction::contradicts_where_paths_meet(
                &mut check.tokens(),
                node,
            )? {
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
fn ended_since(check: &mut Tokens<'_, '_>, reach: Reach) -> Stopping<Reach> {
    if reach != Reach::Ended && !check.tokens.is_unreached() {
        reach_pressed(check)?;
    }
    if reach != Reach::Ended
        && (check.tokens.is_unreached()
            || luminus_checker_asking::unify::never_built_here(&mut check.asking())?.is_some())
    {
        return Ok(Reach::Ended);
    }
    Ok(reach)
}

/// What the reach of an end by rule 5 waits on, pressed where paths meet
/// (`language/syntax.md`, Where paths meet, What waits): the comparisons
/// that wait on it asked at last and its defaults given
/// (`luminus_checker_tokens`, `stages.rs`, `press`), as a request on a
/// path that waits is pressed there. What is still open then is no error
/// of its own: the binder stays stuck and the end is reached. Only what
/// rule 5 of a binder in scope waits on is pressed, not all that waits.
/// Time: a round for each unknown pressed, each its press.
// tidy(forces_wait paths_meet): the reach of an end is a decision read where paths meet
// (`language/syntax.md`, Where paths meet, What waits)
fn reach_pressed(check: &mut Tokens<'_, '_>) -> Stopping<()> {
    let mut asked: Vec<luminus_rules::terms::Unknown> = Vec::new();
    loop {
        let mut on = luminus_checker_asking::unify::never_built_waits_on(&mut check.asking())?;
        on.retain(|unknown| !asked.contains(unknown));
        if on.is_empty() {
            return Ok(());
        }
        asked.extend(&on);
        luminus_checker_tokens::waits::stages::press(
            check,
            luminus_checker_tokens::waits::stages::Boundary::paths_meet(),
            &on,
        )?;
    }
}

/// The requests that wait on the path to here, answered before what the
/// path leaves is read where it meets another (`met`; `loop_heads.rs`,
/// `path`): such a reading takes apart where it stands, and the rest of
/// its block is read under it, so it presses them by the last step of
/// unification, where paths meet (`luminus_checker_tokens`, `stages.rs`,
/// `pressed`). Each round takes up what woke, held or not, the moves of a
/// request among it, and presses what the claims that reserved moves on
/// the path wait on (`waiting.rs`, `claims_wait`). A request that still
/// waits is LUS2002 for what it waits on, but on a part of a loop's head,
/// which is kept, and on a part of a head begun since `heads_since`, the
/// heads begun before the paths that meet here, which it waits on, passed
/// up (`stages.rs`, `Boundary::heads_since`).
/// Time: a round for each request that waits again once taken up, each
/// the comparisons that wait on what it waits on.
// tidy(forces_wait paths_meet): what a path leaves is read where paths meet (`language/tokens.md`,
// A request that waits)
pub(crate) fn pressed(check: &mut Walking<'_>, heads_since: Option<usize>) -> Stopping<()> {
    let at = luminus_checker_tokens::waits::stages::Boundary::paths_meet();
    let at = match heads_since {
        Some(since) => at.heads_since(since),
        None => at,
    };
    luminus_checker_tokens::waits::stages::pressed(check, at, |check| {
        luminus_checker_asking::unify::at_an_end(check, crate::walk::steps::drain)?;
        luminus_checker_tokens::waits::waiting::claims_wait(&mut check.tokens(), true)
    })
}

/// The requests that wait on the path to here, pressed where a reading
/// here takes a place a claim of one of them holds (`places`, each a
/// local and a path in it): a reading of what a claim takes presses it
/// where it stands (`language/tokens.md`, A request that waits), as a
/// later request that the claimed token could answer does
/// (`luminus_checker_tokens`, `waiting.rs`, `blocking`).
/// Whether it pressed, so the reader reads again.
/// Time: O(the places times the claims), and the press where one holds.
pub(crate) fn pressed_where_claimed(
    check: &mut Walking<'_>,
    places: &[(luminus_rules::Local, Vec<u32>)],
) -> Stopping<bool> {
    let claimed = places.iter().any(|(local, path)| {
        luminus_checker_tokens::waits::waiting::claim_holds_in(&mut check.tokens(), *local, path)
    });
    if claimed {
        pressed(check, None)?;
    }
    Ok(claimed)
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
    // waits is answered first (`pressed`). One that waits on a part of a
    // loop's head begun since the meeting began, as a request at an exit
    // on the index at a log the loop carries, waits for that head's
    // decision, which comes before the meeting's: the entry, each call
    // and each exit of a loop are one meeting, read once the body is
    // walked (`language/values.md`, `loop`, The carried type). The end is
    // then read where it stood.
    let since = check.meetings[meeting].heads_before;
    if let AnswerOrWait::Waits(on) =
        Waited::keeping(crate::meetings::meeting::pressed(check, Some(since)))?
    {
        let leaves = Leaves {
            meeting,
            reach,
            value,
        };
        let step = crate::walk::steps::Step::Leaves {
            node,
            leaves,
            expected,
        };
        return crate::walk::steps::postpone(check, step, Some(expected), on, at_node(node));
    }
    let reach = ended_since(&mut check.tokens(), reach)?;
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
            let entries = entries_left(
                &mut lend!(check, Asking),
                &mut check.meetings,
                meeting,
                &answers,
            )?;
            End::Reached(Reached {
                answers,
                entries,
                node,
            })
        }
    };
    let on = constructor_here(&mut lend!(check, Asking), &mut check.meetings, meeting)?;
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
        if let Some((local, _)) =
            luminus_checker_asking::heads::local_of(&check.checker.scope, name)
        {
            crate::places::records::whole(check, node, name, local)?;
        }
    }
    // An end no value reaches gives the refutation where it stands, at
    // the result whatever it comes to: its path ends there, in its branch,
    // and nothing it gives waits on the meeting (`language/syntax.md`,
    // `match`, A branch that contradicts). So whoever reads the path
    // after the `match`, as the search's driver, reads the branch ended
    // where it ends.
    if matches!(check.meetings[meeting].ends[end], End::Refuted) {
        return match value {
            EndValue::Named(_) => refuted(&mut check.tokens(), node, expected),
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
    given_once_decided(check, node, given, expected)
}

/// An end whose press waited on a part of a loop's head begun since its
/// meeting began (`met`), read where it stood once that head is decided.
pub(crate) struct Leaves {
    meeting: usize,
    reach: Reach,
    value: EndValue,
}

/// An end that waited on a part of a loop's head, taken up where it stood
/// once the head is decided: it is met as it would have been.
pub(crate) fn left<'s>(
    check: &mut Walking<'s>,
    node: Node,
    leaves: Leaves,
    expected: Expected,
) -> Stopping<Typed> {
    let Leaves {
        meeting,
        reach,
        value,
    } = leaves;
    met(check, node, (meeting, reach), value, expected)
}

/// An end that gives once its meeting is decided: a step that waits on
/// what the result still waits on (`steps.rs`, `Step::Meet`). Taken up
/// before the meeting is decided, as where a loop's head is decided first
/// and a call of its join point fixes part of the result, it waits again
/// on what is left open: the decision solves that too.
pub(crate) fn given_once_decided(
    check: &mut Walking<'_>,
    node: Node,
    given: Given,
    expected: Expected,
) -> Stopping<Typed> {
    let Some(on) = check
        .checker
        .rules
        .converting()
        .waits_on(expected.type_())?
    else {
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
    let end = crate::walk::statement::ValueOfAnEnd(true);
    let named = luminus_structures::setting::with(check, end, |check| {
        crate::statement_end::ends::ended(check, |check| match value {
            Some(value) => crate::blocks::binding::bind_unnamed(check, value, Some(asked.type_())),
            None => crate::blocks::binding::bind_walked_value(check, node, &mut |check| {
                crate::blocks::block::block_value(check, node, None, Some(asked))
            }),
        })
    })?;
    Ok(crate::paths::path_end::Given::Named(named))
}
