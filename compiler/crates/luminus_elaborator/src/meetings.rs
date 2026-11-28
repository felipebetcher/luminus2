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
//! type so far with its opened parts open; where no token answers, the
//! token of its former that keeps the most of it. A token an end leaves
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
//! fit needs none of this: the kernel's count reads its path as ended. Lean closes such a goal by `absurd`; Rust types a `match`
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
//! on it (`walk.rs`, `Step::Meet`). When the `match` is walked the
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
//! have one index there (`logged`); with none its index is a part as any
//! other. At each end a value reaches, once what crosses is answered,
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
//! and for each token that crosses one request of the search and one
//! comparison, O(the parts of its type), and for each of its logs with a
//! start one taking off, O(the layers its index adds); to decide, O(the
//! opened parts squared times the ends) to share them. Space: for each
//! end, one token for each that crosses, and the entries of each log.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{BinderPart, DefaultPart, Expected, Fresh, Shape, Typed, Value};
use luminus_syntax::Node;
use luminus_terms::{Read as _, Unknown};

use crate::elaboration::{Elab, Elaborator, Stop, Tried, node as at_node};
use crate::tokens::Held;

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
    handed: Vec<crate::loops::Handed<'s>>,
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
    over: Option<(luminus_kernel::Local, Vec<Option<u32>>)>,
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

/// The result of a loop's join point, read under its binders.
struct Inner {
    unknown: Unknown,
    rebinding: crate::writes::Rebinding,
    level: crate::writes::WriterLevel,
    open: usize,
}

/// A token that crosses: the outside token the first end left unspent,
/// where it is one, its type at that end, and the parts of that type
/// opened, each by the positions of the arguments on the way down from
/// the top.
struct Crossing {
    outside: Option<(luminus_kernel::Local, Vec<u32>)>,
    /// The outside local it is or stands for, by which it is named after.
    origin: Option<luminus_kernel::Local>,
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
    log: crate::log_entries::Log,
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
struct Decided {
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
    /// kernel's count reads that the path has ended there.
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
    entries: Vec<Vec<Option<crate::log_entries::Taken>>>,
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
    Named(luminus_kernel::Local),
    Part(Typed),
}

/// A `match` whose ends meet begins: its result, an unknown type, and its
/// place among `Elaboration::meetings`.
pub(crate) fn begin<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (written, handed): (Vec<&'s str>, Vec<crate::loops::Handed<'s>>),
    value: Expected,
) -> Elab<(usize, Expected)> {
    let result = crate::expression::unknown_expected(check, node)?;
    let depth = check.elaboration.scope.len();
    let begun_unreached =
        check.elaboration.unreached != 0 || crate::unify::never_built_here(check)?.is_some();
    let mut starts = Vec::new();
    for (_, held) in crate::unify::live_held(check)? {
        if crate::log_entries::declares_log(check, held.type_)? {
            starts.push(held);
        }
    }
    let run = &mut check.elaboration;
    run.meetings.push(Meeting {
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
    Ok((run.meetings.len() - 1, result))
}

/// An end of a `match` whose ends meet: its value walked, named where
/// something stands between it and where it is given, the cells bound
/// since `depth` ended, what crosses answered, and then a step that waits
/// for the meeting to be decided.
pub(crate) fn end<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (ends, value): (usize, Option<Node>),
    depth: usize,
    expected: Expected,
) -> Elab<Typed> {
    let meeting = check
        .elaboration
        .context
        .get::<crate::writes::Ends>(ends)
        .meeting()
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    // A meeting decided before its ends were walked, with nothing
    // crossing, gives each end's value, or its tuple, as any part does,
    // at the type its branch is checked at (`decided_asked`). One where
    // tokens cross answers them at each end first (`met`). An end no value
    // reaches gives the refutation, and its path ends there with what it
    // holds.
    if let Some(tuple) = decided_with_nothing_crossing(check, meeting) {
        let asked = decided_asked(check, (ends, meeting), tuple, expected)?;
        let reach = reached(check, node, meeting)?;
        let named = Some(named_value(check, node, value, asked)?);
        let reach = ended_since(check, reach)?;
        crate::cells::ended_at(check, node, depth, false)?;
        if reach == Reach::Refuted {
            return refuted(check, node, expected);
        }
        return match (tuple, named) {
            (true, named) => {
                let named = match named {
                    Some(Value::Local(local)) => Some(local),
                    Some(_) => return Err(luminus_kernel::Wrong::Malformed.into()),
                    None => None,
                };
                crate::writes::exit(check, node, ends, named, expected)
            }
            (false, Some(Value::Local(local))) => {
                let typed = check.variable(Fresh::NEW, local)?;
                crate::expression::checked(check, node, typed, expected)
            }
            (false, _) => crate::statements::block_value(check, node, None, Some(expected)),
        };
    }
    let asked = value_asked(check, ends, meeting)?;
    let cells = crate::cells::ending(check, depth, value);
    // The value is made first. It is a statement where a cell it reads
    // ends after it, or where a token is live: what the value asks of the
    // search is answered at the end of that statement, before what the
    // end leaves is read, a move of the search may stand between it and
    // the tuple, and the tuple takes it inside its rule. Otherwise it is
    // the part as walked, which the end gives as it is. At an end no
    // value reaches it is a statement too, which stands before the
    // refutation the end gives.
    let reach = reached(check, node, meeting)?;
    let tuple = tuple_asked(check, reach, meeting)?;
    let named = match cells || tuple || reach == Reach::Refuted {
        true => Some(named_value(check, node, value, asked)?),
        false => None,
    };
    crate::cells::ended_at(check, node, depth, false)?;
    let value = match named {
        Some(Value::Local(local)) => EndValue::Named(local),
        Some(_) => return Err(luminus_kernel::Wrong::Malformed.into()),
        None => EndValue::Part(crate::statements::block_value(
            check,
            node,
            value,
            Some(asked),
        )?),
    };
    met(check, node, (meeting, reach), value, expected)
}

/// Where a meeting is decided and no token crosses it, whether its
/// result is a tuple; none otherwise.
fn decided_with_nothing_crossing(check: &Elaborator<'_>, meeting: usize) -> Option<bool> {
    check.elaboration.meetings[meeting]
        .decided
        .as_ref()
        .filter(|decided| decided.crosses.is_empty())
        .map(|decided| decided.tuple)
}

/// The type an end's value is asked at: the value of the meeting, as the
/// part in work reads it where the end stands, under the binders of a
/// loop's body where the loop's exits meet.
fn value_asked(check: &mut Elaborator<'_>, ends: usize, meeting: usize) -> Elab<Expected> {
    let outside = check.elaboration.meetings[meeting].value;
    let here = check
        .elaboration
        .context
        .get::<crate::writes::Ends>(ends)
        .value();
    if here == outside.type_() {
        return Ok(outside);
    }
    let typed = check.written_typed(here)?;
    Ok(check.as_expected(&typed)?)
}

/// The type an end's value is asked at once its meeting is decided: its
/// place in what the end gives at the type expected there, which is the
/// result of the `match` with the scrutinee read as the constructor of the
/// branch, by the kernel's refinement where the scrutinee is a variable
/// and by the motive where the rows abstract it (`rows.rs`). Where the end
/// gives the value alone, that is the type expected. Where it gives the
/// tuple, a refinement reads the value of the meeting so where the end
/// stands (`value_asked`); over an abstracted scrutinee it is the field
/// `value` of the tuple type expected, after the names written at their
/// values there, where they fit it: where one does not, the rule of the
/// tuple says so (`writes.rs`, `exit`). O(the names written).
fn decided_asked(
    check: &mut Elaborator<'_>,
    (ends, meeting): (usize, usize),
    tuple: bool,
    expected: Expected,
) -> Elab<Expected> {
    if !tuple {
        return Ok(expected);
    }
    let asked = value_asked(check, ends, meeting)?;
    if !check.elaboration.meetings[meeting].abstracted {
        return Ok(asked);
    }
    let written = check.elaboration.meetings[meeting].written.clone();
    let tried = crate::elaboration::attempt(check, |check| {
        let weak = check.weak_head(expected.type_())?;
        let mut telescope = check.open(weak)?;
        for name in written {
            let local = crate::writes::current_local(check, name)?;
            if crate::unify::give_fitted(check, &mut telescope, Value::Local(local)).is_err() {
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
fn tuple_asked(check: &mut Elaborator<'_>, reach: Reach, meeting: usize) -> Elab<bool> {
    let reached = reach == Reach::Reached;
    let at = &check.elaboration.meetings[meeting];
    let asks = reached
        && at
            .crossing
            .as_ref()
            .is_some_and(|crossing| !crossing.is_empty());
    Ok(!at.written.is_empty()
        || !at.handed.is_empty()
        || asks
        || (reached && !crate::unify::live_held(check)?.is_empty()))
}

/// A `break` of a loop whose exits meet: its value, named where the path
/// left (`paths.rs`), or the block's with none.
pub(crate) fn broken<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (ends, meeting): (usize, usize),
    named: Option<luminus_kernel::Local>,
    expected: Expected,
) -> Elab<Typed> {
    let asked = value_asked(check, ends, meeting)?;
    if decided_with_nothing_crossing(check, meeting).is_some() {
        return crate::writes::exit(check, node, ends, named, expected);
    }
    let reach = reached(check, node, meeting)?;
    let value = match named {
        Some(local) => EndValue::Named(local),
        None => match tuple_asked(check, reach, meeting)? || reach == Reach::Refuted {
            true => match named_value(check, node, None, asked)? {
                Value::Local(local) => EndValue::Named(local),
                _ => return Err(luminus_kernel::Wrong::Malformed.into()),
            },
            false => EndValue::Part(crate::statements::block_value(
                check,
                node,
                None,
                Some(asked),
            )?),
        },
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
fn reached(check: &mut Elaborator<'_>, node: Node, meeting: usize) -> Elab<Reach> {
    if check.elaboration.unreached != 0 || crate::unify::never_built_here(check)?.is_some() {
        return Ok(Reach::Ended);
    }
    let at_stake = check.elaboration.meetings[meeting]
        .crossing
        .as_ref()
        .is_some_and(|crossing| !crossing.is_empty())
        || !crate::unify::live_held(check)?.is_empty();
    Ok(match at_stake && crate::tokens::contradicts(check, node)? {
        true => Reach::Refuted,
        false => Reach::Reached,
    })
}

/// An end its value has ended since it was asked whether a value reaches
/// it, as one that gives a value of a type no constructor of which can be
/// built, or where the search answered a request of the value by the
/// contradiction and left it in scope (`tokens::refuted_in_front`): the
/// kernel's count reads that path as ended, and it gives its value as
/// such an end does. So what the value brings into scope, as the access a
/// read answered so gives back, is asked nothing. Asked once the value is
/// made: by `met`, which is handed it, and where a meeting decided before
/// its end names the value.
fn ended_since(check: &mut Elaborator<'_>, reach: Reach) -> Elab<Reach> {
    if reach != Reach::Ended
        && (check.elaboration.unreached != 0 || crate::unify::never_built_here(check)?.is_some())
    {
        return Ok(Reach::Ended);
    }
    Ok(reach)
}

/// An end once its value is made and its cells ended: what crosses
/// answered, then a step that waits for the meeting to be decided.
/// `reach` is what was asked before the value was walked, and whether
/// the value ended the path since is read here, where the value is.
fn met<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (meeting, reach): (usize, Reach),
    value: EndValue,
    expected: Expected,
) -> Elab<Typed> {
    // What the end leaves is read here, so a request on its path that
    // waits is answered first (`tokens/waiting.rs`, `pressed`).
    crate::tokens::pressed(check)?;
    let reach = ended_since(check, reach)?;
    // An end in a branch no value reaches fixes nothing and is asked
    // nothing: it need not leave what the others leave.
    let first = reach == Reach::Reached && check.elaboration.meetings[meeting].crossing.is_none();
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
    let run = &mut check.elaboration;
    let end = run.meetings[meeting].ends.len();
    run.meetings[meeting].ends.push(answers);
    if let Some((_, ends)) = run.meetings[meeting].over.as_mut() {
        ends.push(on);
    }
    // A written record whose fields were written is bound whole here,
    // where a statement can stand in front.
    let written = check.elaboration.meetings[meeting].written.clone();
    for name in written {
        if let Some((Value::Local(local), _)) = crate::writes::local_of(check, name) {
            crate::records::whole(check, node, name, local)?;
        }
    }
    let given = Given {
        meeting,
        end,
        value,
    };
    // A meeting decided before this end, where tokens cross, gives the
    // end's tuple at once, at the result decided.
    if check.elaboration.meetings[meeting].decided.is_some() {
        return give(check, node, given, expected);
    }
    // The end's tuple waits on the decision, which solves the meeting's
    // result once it has written what it decided: the type the end is
    // asked at may wait on another unknown, as a part of a loop's head
    // that a step keeps before the meeting is decided.
    let result = check.elaboration.meetings[meeting].result.type_();
    let on = match check.waits_on(result)? {
        Some(on) => on,
        None => check
            .waits_on(expected.type_())?
            .ok_or(luminus_kernel::Wrong::Malformed)?,
    };
    let holds = match &given.value {
        EndValue::Part(part) => Some(part.holds_what()),
        EndValue::Named(_) => None,
    };
    let step = crate::walk::Step::Meet {
        node,
        given,
        expected,
    };
    let placeholder = crate::walk::postpone(check, step, Some(expected), on, at_node(node))?;
    Ok(match holds {
        Some(holds) => placeholder.holding_as(holds),
        None => placeholder,
    })
}

/// The value of an end as a statement with no name, of the type of the
/// value of the `match`: the one written, or the block's with none, whose
/// fields left out are found there.
fn named_value(
    check: &mut Elaborator<'_>,
    node: Node,
    value: Option<Node>,
    asked: Expected,
) -> Elab<Value> {
    let since = crate::unify::Since::begin(check);
    let named = match value {
        Some(value) => crate::statements::bind_unnamed(check, value, Some(asked.type_()))?,
        None => crate::statements::bind_walked_value(check, node, &mut |check| {
            crate::statements::block_value(check, node, None, Some(asked))
        })?,
    };
    crate::unify::settle_statement(check, since)?;
    Ok(named)
}

/// What the first end that falls through leaves fixes what crosses:
/// every token live there, each with the parts opened that name a local
/// of the `match`.
fn fixed(
    check: &mut Elaborator<'_>,
    node: Node,
    meeting: usize,
    given: Option<luminus_kernel::Local>,
) -> Elab<Vec<Held>> {
    let depth = check.elaboration.meetings[meeting].depth;
    let live = left(check, given)?;
    let mut crossing = Vec::with_capacity(live.len());
    let mut answers = Vec::with_capacity(live.len());
    for (position, held) in live {
        let outside = (position < depth).then(|| (held.local, held.path.clone()));
        // A token a loop carries stands for the outside one it was.
        let origin = match held.path.is_empty() {
            true => {
                let origin = check.elaboration.origin_of(held.local);
                let level = check
                    .elaboration
                    .locals
                    .get(&origin)
                    .map(|&binder| check.elaboration.binders[binder as usize].level as usize);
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
    check.elaboration.meetings[meeting].crossing = Some(crossing);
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
fn logged(
    check: &mut Elaborator<'_>,
    meeting: usize,
    held: &Held,
    origin: Option<luminus_kernel::Local>,
) -> Elab<Vec<Logged>> {
    let starts = check.elaboration.meetings[meeting].starts.clone();
    if starts.is_empty() {
        return Ok(Vec::new());
    }
    let logs = crate::log_entries::logs_of(check, held.type_)?;
    if logs.is_empty() {
        return Ok(Vec::new());
    }
    let itself = starts.iter().find(|start| {
        (start.local == held.local && start.path == held.path)
            || (start.path.is_empty() && Some(start.local) == origin)
    });
    let chosen: Vec<Held> = match itself {
        Some(start) => vec![start.clone()],
        None => {
            let former = crate::tokens::token_head(check, held.type_)?;
            let mut candidates = Vec::new();
            for start in starts {
                if former.is_none() || crate::tokens::token_head(check, start.type_)? != former {
                    continue;
                }
                let mut differ = differing(check, held.type_, &[], start.type_)?;
                differ.retain(|path| {
                    !logs
                        .iter()
                        .any(|log| path.first() == Some(&(log.position as u32)))
                });
                candidates.push((start, differ));
            }
            covering(candidates)
        }
    };
    let Some(first) = chosen.first() else {
        return Ok(Vec::new());
    };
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
    check: &mut Elaborator<'_>,
    meeting: usize,
    answers: &[Held],
) -> Elab<Vec<Vec<Option<crate::log_entries::Taken>>>> {
    let mut entries = Vec::with_capacity(answers.len());
    for (at, held) in answers.iter().enumerate() {
        let logs = check.elaboration.meetings[meeting]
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
                luminus_kernel::Step::Unfold,
                luminus_kernel::Step::Argument(position),
            ];
            taken.push(crate::log_entries::taken_off(
                check,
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
/// the parts its answers open.
fn answered(
    check: &mut Elaborator<'_>,
    node: Node,
    meeting: usize,
    given: Option<luminus_kernel::Local>,
) -> Elab<Vec<Held>> {
    let count = check.elaboration.meetings[meeting]
        .crossing
        .as_ref()
        .map_or(0, Vec::len);
    let mut answers: Vec<Held> = Vec::with_capacity(count);
    for at in 0..count {
        let (outside, type_, opened) = {
            let crossing = &check.elaboration.meetings[meeting]
                .crossing
                .as_ref()
                .unwrap()[at];
            (
                crossing.outside.clone(),
                crossing.type_,
                crossing.opened.clone(),
            )
        };
        // An outside token still unused on this path is that token.
        if let Some((local, path)) = outside
            && crate::tokens::index::spent(check, local, &path).is_none()
            && let Some(held) = live_as(check, local, &path)?
        {
            answers.push(held);
            continue;
        }
        let held = match request(check, node, (type_, &opened), given)? {
            Some(held) => held,
            None => kept_most(check, node, (type_, &opened), (&answers, given))?,
        };
        let differ = differing(check, type_, &opened, held.type_)?;
        if let Some(crossing) = check.elaboration.meetings[meeting].crossing.as_mut() {
            crossing[at].opened.extend(differ);
        }
        answers.push(held);
    }
    // A token this end leaves that nothing asked crosses on no path.
    for (_, held) in left(check, given)? {
        let taken = answers
            .iter()
            .any(|answer| answer.local == held.local && answer.path == held.path);
        if !taken {
            return Err(check.elaboration.error_found_by(
                Code::TokensDifferWherePathsMeet,
                "syntax.md#where-paths-meet",
                at_node(node),
                Message::new(
                    "this path leaves a token the first path of the `match` does not: use it, or leave it on every path",
                ),
            ));
        }
    }
    Ok(answers)
}

/// The tokens an end leaves: those live there, but what its value holds.
fn left(
    check: &mut Elaborator<'_>,
    given: Option<luminus_kernel::Local>,
) -> Elab<Vec<(usize, Held)>> {
    let mut live = crate::unify::live_held(check)?;
    live.retain(|(_, held)| Some(held.local) != given);
    Ok(live)
}

/// A token of the scope at a local and a path, where no use spent it.
fn live_as(
    check: &mut Elaborator<'_>,
    local: luminus_kernel::Local,
    path: &[u32],
) -> Elab<Option<Held>> {
    Ok(crate::unify::live_held(check)?
        .into_iter()
        .map(|(_, held)| held)
        .find(|held| held.local == local && held.path == path))
}

/// The search asked for a token of `type_` with the arguments that hold
/// an opened part open: the token, after its moves, or none where none
/// answers, with nothing written. The end's value holds what it gives,
/// and answers nothing.
fn request(
    check: &mut Elaborator<'_>,
    node: Node,
    (type_, opened): (Value, &[Vec<u32>]),
    given: Option<luminus_kernel::Local>,
) -> Elab<Option<Held>> {
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
        let (asked, holes) = open_arguments(check, node, type_, opened)?;
        let Some(held) = crate::tokens::answer(check, node, asked, given)? else {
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
                    let _ = check.solve_to(unknown, value, None)?;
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
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
    opened: &[Vec<u32>],
) -> Elab<(Value, Vec<(Unknown, usize)>)> {
    let Some(mut values) = arguments(check, type_)? else {
        return Ok((type_, Vec::new()));
    };
    let mut holes = Vec::new();
    let types = argument_types(check, type_, &values)?;
    for (at, value) in values.iter_mut().enumerate() {
        if opened.iter().any(|path| path.first() == Some(&(at as u32))) {
            let Some(&binder) = types.get(at) else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            let typed = check.written_typed(binder)?;
            let expected = check.as_expected(&typed)?;
            let (unknown, hole) = crate::expression::unknown_at(
                check,
                expected,
                at_node(node),
                crate::unknowns::Purpose::Made,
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
    check: &mut Elaborator<'_>,
    node: Node,
    (type_, opened): (Value, &[Vec<u32>]),
    (answered, given): (&[Held], Option<luminus_kernel::Local>),
) -> Elab<Held> {
    match most(check, (type_, opened), (answered, given))? {
        Most::One(held) => Ok(held),
        Most::None => Err(missing(check, node)),
        Most::Several => Err(check.elaboration.error_found_by(
            Code::TokensDifferWherePathsMeet,
            "syntax.md#where-paths-meet",
            at_node(node),
            Message::new(
                "two tokens here could be the one the first path of the `match` leaves, and neither keeps more of it: use one before the end",
            ),
        )),
    }
}

/// The token of the former of `type_` that keeps the most of it where the
/// walk stands, none where none does or two keep as much: a loop's head
/// reads it at a call, and the call says what is wrong when it is made.
pub(crate) fn keeping_most(
    check: &mut Elaborator<'_>,
    type_: Value,
    answered: &[Held],
) -> Elab<Option<Held>> {
    Ok(match most(check, (type_, &[]), (answered, None))? {
        Most::One(held) => Some(held),
        Most::None | Most::Several => None,
    })
}

/// Which token keeps the most of a type.
enum Most {
    One(Held),
    None,
    Several,
}

/// The live token of the former of `type_`, not answered already and not
/// the value given, whose parts that differ from `type_` with `opened`
/// open are among those of every other.
fn most(
    check: &mut Elaborator<'_>,
    (type_, opened): (Value, &[Vec<u32>]),
    (answered, given): (&[Held], Option<luminus_kernel::Local>),
) -> Elab<Most> {
    let Some(former) = crate::tokens::token_head(check, type_)? else {
        return Ok(Most::None);
    };
    let mut candidates: Vec<(Held, Vec<Vec<u32>>)> = Vec::new();
    for (_, held) in crate::unify::live_held(check)? {
        if Some(held.local) == given
            || answered
                .iter()
                .any(|answer| answer.local == held.local && answer.path == held.path)
            || crate::tokens::token_head(check, held.type_)?.as_ref() != Some(&former)
        {
            continue;
        }
        let differ = differing(check, type_, opened, held.type_)?;
        candidates.push((held, differ));
    }
    let none = candidates.is_empty();
    let mut best = covering(candidates);
    Ok(match best.len() {
        1 => Most::One(best.swap_remove(0)),
        0 if none => Most::None,
        _ => Most::Several,
    })
}

/// The candidates whose parts that differ are among those of every
/// other: those that keep the most.
fn covering<T>(candidates: Vec<(T, Vec<Vec<u32>>)>) -> Vec<T> {
    let covers = |small: &[Vec<u32>], large: &[Vec<u32>]| {
        small
            .iter()
            .all(|path| large.iter().any(|other| path.starts_with(other)))
    };
    let best: Vec<bool> = (0..candidates.len())
        .map(|one| {
            (0..candidates.len()).all(|other| covers(&candidates[one].1, &candidates[other].1))
        })
        .collect();
    candidates
        .into_iter()
        .zip(best)
        .filter_map(|((candidate, _), best)| best.then_some(candidate))
        .collect()
}

/// The error of a token the first end leaves that this one has none of.
fn missing(check: &mut Elaborator<'_>, node: Node) -> Stop {
    check.elaboration.error_found_by(
        Code::TokensDifferWherePathsMeet,
        "syntax.md#where-paths-meet",
        at_node(node),
        Message::new(
            "the first path of the `match` leaves a token this one does not: leave it here too, or use it on that path",
        ),
    )
}

/// The error of a token whose type names what only its branch has.
fn stays_in_branch(check: &mut Elaborator<'_>, node: Node) -> Stop {
    check.elaboration.error_found_by(
        Code::TokensDifferWherePathsMeet,
        "syntax.md#where-paths-meet",
        at_node(node),
        Message::new(
            "a token here has a type that names what only this branch has: give it in the value of the branch",
        ),
    )
}

/// The parts at which `other` differs from `type_` with `opened` open,
/// compared from the top: the former is the same, each argument is kept
/// where it converts, compared in turn where both are one head called on
/// arguments, and opened otherwise.
fn differing(
    check: &mut Elaborator<'_>,
    type_: Value,
    opened: &[Vec<u32>],
    other: Value,
) -> Elab<Vec<Vec<u32>>> {
    let mut found = Vec::new();
    let (Some(mine), Some(theirs)) = (arguments(check, type_)?, arguments(check, other)?) else {
        return Ok(found);
    };
    for (at, (mine, theirs)) in mine.into_iter().zip(theirs).enumerate() {
        differ(check, (mine, theirs), vec![at as u32], opened, &mut found)?;
    }
    Ok(found)
}

fn differ(
    check: &mut Elaborator<'_>,
    (mine, theirs): (Value, Value),
    path: Vec<u32>,
    opened: &[Vec<u32>],
    found: &mut Vec<Vec<u32>>,
) -> Elab<()> {
    if opened.iter().any(|open| path.starts_with(open)) {
        return Ok(());
    }
    if check.converts_with_parts_open(mine, theirs)? {
        return Ok(());
    }
    if same_head(check, mine, theirs)?
        && let (Some(left), Some(right)) = (arguments(check, mine)?, arguments(check, theirs)?)
    {
        for (at, pair) in left.into_iter().zip(right).enumerate() {
            let mut deeper = path.clone();
            deeper.push(at as u32);
            check.nested(|check| differ(check, pair, deeper, opened, found))?;
        }
        return Ok(());
    }
    found.push(path);
    Ok(())
}

/// The parts of a value that name a local of the scope from `depth` on,
/// as deep as the value is a head called on arguments.
fn inside(
    check: &mut Elaborator<'_>,
    value: Value,
    depth: usize,
    path: Vec<u32>,
    found: &mut Vec<Vec<u32>>,
) -> Elab<()> {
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

/// Whether a value names a local bound in the scope from `depth` on.
fn names_inside(check: &mut Elaborator<'_>, value: Value, depth: usize) -> Elab<bool> {
    for local in check.locals_named(value)? {
        let run = &check.elaboration;
        let level = run
            .locals
            .get(&local)
            .map(|&binder| run.binders[binder as usize].level as usize);
        if level.is_some_and(|level| level >= depth) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The arguments of a former, a constructor or a declared member called
/// on them, read before any definition in it is unfolded; none for any
/// other value.
pub(crate) fn arguments(check: &mut Elaborator<'_>, value: Value) -> Elab<Option<Vec<Value>>> {
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(value)? else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    Ok(Some(values))
}

/// Whether two values are one former, constructor or declared member.
fn same_head(check: &mut Elaborator<'_>, one: Value, other: Value) -> Elab<bool> {
    let (Shape::Rigid(left, _), _) = check.shape(one)? else {
        return Ok(false);
    };
    let (Shape::Rigid(right, _), _) = check.shape(other)? else {
        return Ok(false);
    };
    Ok(crate::shapes::same_member(&left, &right))
}

/// The types of the binders of the head of a value called on `values`,
/// each under the values before it.
pub(crate) fn argument_types(
    check: &mut Elaborator<'_>,
    value: Value,
    values: &[Value],
) -> Elab<Vec<Value>> {
    let forced = check.force(value)?;
    let Some(declared) = check.head_type(forced)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let mut telescope = check.telescope(declared)?;
    let mut types = Vec::with_capacity(values.len());
    for &value in values {
        if telescope.given() >= telescope.count() {
            break;
        }
        types.push(check.parameter(&telescope)?);
        crate::unify::give_fitted(check, &mut telescope, value)?;
    }
    Ok(types)
}

/// The part of a value at a path, and the type of its binder there.
pub(crate) fn part_at(
    check: &mut Elaborator<'_>,
    value: Value,
    path: &[u32],
) -> Elab<Option<(Value, Value)>> {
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
    check: &mut Elaborator<'_>,
    (meeting, at): (usize, usize),
    type_: Value,
    parts: &[(&Opening, Value)],
) -> Elab<Value> {
    let mut paths: Vec<(Vec<u32>, Value)> = Vec::with_capacity(parts.len());
    for &(part, value) in parts {
        paths.push(match part {
            Opening::Argument(path) => (path.clone(), value),
            Opening::Entries(log) => {
                let Logged { log, start } = check.elaboration.meetings[meeting]
                    .crossing
                    .as_ref()
                    .unwrap()[at]
                    .logs[*log];
                let index = crate::log_entries::joined(check, &log, start, value)?;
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
fn replaced(check: &mut Elaborator<'_>, value: Value, parts: &[(&[u32], Value)]) -> Elab<Value> {
    if let Some((_, whole)) = parts.iter().find(|(path, _)| path.is_empty()) {
        return Ok(*whole);
    }
    if parts.is_empty() {
        return Ok(value);
    }
    let Some(mut values) = arguments(check, value)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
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
        .ok_or(luminus_kernel::Wrong::Malformed)?)
}

/// The value of an opened part at an end: the part of its answer's type
/// at the path, or of the type the crossing was fixed at, where the two
/// were one there; or what the end added to the start of a log. LUS2001
/// where its index does not hold the start under what it added: a log
/// only grows.
fn opened_at(
    check: &mut Elaborator<'_>,
    meeting: usize,
    end: usize,
    (crossing, part): (usize, &Opening),
) -> Elab<Value> {
    let End::Reached(reached) = &check.elaboration.meetings[meeting].ends[end] else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let held = reached.answers[crossing].type_;
    let path = match part {
        Opening::Argument(path) => path,
        Opening::Entries(log) => {
            if let Some(taken) = &reached.entries[crossing][*log] {
                return Ok(taken.entry);
            }
            let node = reached.node;
            let Logged { log, start } = check.elaboration.meetings[meeting]
                .crossing
                .as_ref()
                .unwrap()[crossing]
                .logs[*log];
            let index =
                part_at(check, held, &[log.position as u32])?.map_or(held, |(index, _)| index);
            let at = at_node(node);
            return Err(crate::log_entries::not_held(check, at, (index, start)));
        }
    };
    if let Some((value, _)) = part_at(check, held, path)? {
        return Ok(value);
    }
    let fixed = check.elaboration.meetings[meeting]
        .crossing
        .as_ref()
        .unwrap()[crossing]
        .type_;
    part_at(check, fixed, path)?
        .map(|(value, _)| value)
        .ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// The type of an opened part: of the argument at its path in the type the
/// crossing was fixed at, or of the index of its log.
fn opened_type(
    check: &mut Elaborator<'_>,
    meeting: usize,
    (crossing, part): (usize, &Opening),
) -> Elab<Option<Value>> {
    let at = &check.elaboration.meetings[meeting]
        .crossing
        .as_ref()
        .unwrap()[crossing];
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
fn openings(check: &mut Elaborator<'_>, meeting: usize, at: usize) -> Elab<Vec<Opening>> {
    let (opened, logs) = {
        let crossing = &check.elaboration.meetings[meeting]
            .crossing
            .as_ref()
            .unwrap()[at];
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
    let ends = check.elaboration.meetings[meeting].ends.len();
    for log in entries {
        let part = Opening::Entries(log);
        for end in 0..ends {
            if check.elaboration.meetings[meeting].ends[end]
                .answers()
                .is_some()
            {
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
pub(crate) fn decide(check: &mut Elaborator<'_>, node: Node, meeting: usize) -> Elab<bool> {
    if let Some(decided) = check.elaboration.meetings[meeting].decided.as_ref() {
        return Ok(decided.tuple);
    }
    let (count, ends) = {
        let meeting = &check.elaboration.meetings[meeting];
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
    // is (`heads.rs`).
    let depth = check.elaboration.meetings[meeting].depth;
    for at in 0..count {
        let type_ = check.elaboration.meetings[meeting]
            .crossing
            .as_ref()
            .unwrap()[at]
            .type_;
        let mut opened = Vec::new();
        if let Some(arguments) = arguments(check, type_)? {
            for (position, argument) in arguments.into_iter().enumerate() {
                inside(check, argument, depth, vec![position as u32], &mut opened)?;
            }
        }
        for end in 0..ends {
            let Some(answer) = check.elaboration.meetings[meeting].ends[end]
                .answers()
                .map(|answers| answers[at].type_)
            else {
                continue;
            };
            let differ = differing(check, type_, &opened, answer)?;
            opened.extend(differ);
        }
        if let Some(crossing) = check.elaboration.meetings[meeting].crossing.as_mut() {
            crossing[at].opened = opened;
        }
    }
    // An outside token every end left as it was does not cross.
    let mut crosses = Vec::with_capacity(count);
    for at in 0..count {
        let run = &check.elaboration;
        let crossing = &run.meetings[meeting].crossing.as_ref().unwrap()[at];
        let stays = crossing.outside.as_ref().is_some_and(|(local, path)| {
            run.meetings[meeting]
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
                    if check.elaboration.meetings[meeting].ends[end]
                        .answers()
                        .is_none()
                    {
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
    // already. An end the kernel reads as ended says so itself.
    let ended = &check.elaboration.meetings[meeting].ends;
    let unreached = !check.elaboration.meetings[meeting].begun_unreached
        && !check.elaboration.meetings[meeting].read_early
        && ended.iter().any(|end| matches!(end, End::Refuted))
        && ended.iter().all(|end| end.answers().is_none());
    let tuple = !crosses.is_empty()
        || unreached
        || !check.elaboration.meetings[meeting].written.is_empty()
        || !check.elaboration.meetings[meeting].handed.is_empty();
    check.elaboration.meetings[meeting].decided = Some(Decided {
        crosses,
        shared,
        read,
        tuple,
        unreached,
    });
    let result = check.elaboration.meetings[meeting].result;
    let decided = match tuple {
        true => {
            let typed = result_type(check, meeting)?;
            check.value(&typed)?
        }
        false => check.elaboration.meetings[meeting].value.type_(),
    };
    // The result of each join point is that type read under its binders.
    let inner = std::mem::take(&mut check.elaboration.meetings[meeting].inner);
    for one in inner {
        let standing = crate::elaboration::standing_of(check, one.unknown);
        let depth = check.writer().unknown_depth(one.unknown);
        let there = crate::elaboration::Surroundings {
            standing,
            depth,
            parts: crate::elaboration::Parts::Kept,
        };
        crate::elaboration::elsewhere(check, there, |check| {
            let typed = one.rebinding.written(check, decided, one.level, one.open)?;
            let fitted = check.fill_unknown(one.unknown, typed)?;
            crate::unify::fitted_at(check, fitted, at_node(node))
        })?;
    }
    // The result is that type, not one it fits: it is solved to it.
    match check.waits_on(result.type_())? {
        Some(unknown) => {
            if check.solve_to(unknown, decided, None)?.is_err() {
                crate::unify::fits(check, decided, result.type_(), at_node(node))?;
            }
        }
        None => crate::unify::fits(check, decided, result.type_(), at_node(node))?,
    }
    crate::unify::drain(check)?;
    Ok(tuple)
}

/// The tuple type of the result: the written names at their types, the
/// value, the opened parts, erased, then the tokens that cross at their
/// types over those parts.
fn result_type(check: &mut Elaborator<'_>, meeting: usize) -> Elab<Typed> {
    let (written, handed, value, shared, crosses, read, unreached) = {
        let meeting = &check.elaboration.meetings[meeting];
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
    let mut fields: Vec<(Option<&str>, Value, Option<luminus_terms::Class>)> = Vec::new();
    for name in &written {
        fields.push((
            Some(*name),
            crate::writes::type_of(check, name)?,
            crate::writes::mark_of(check, name),
        ));
    }
    fields.push((Some("value"), value, None));
    for &one in &handed {
        let local = crate::loops::standing(check, one)?;
        let mark = check.elaboration.mark_of_local(local);
        fields.push((one.name, check.local_type(local), mark));
    }
    for members in &shared {
        let (at, part) = &members[0];
        let Some(type_) = opened_type(check, meeting, (*at, part))? else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        fields.push((None, type_, Some(luminus_terms::Class::Ghost)));
    }
    if unreached {
        let empty = crate::contents::library_value(check, crate::roles::Role::Empty, &[])?
            .ok_or(luminus_kernel::Wrong::Malformed)?;
        fields.push((None, empty, Some(luminus_terms::Class::Ghost)));
    }
    let first = fields.len();
    let depth = check.elaboration.scope.len();
    // The fields are named by their levels in the writer
    // (`writes::WriterLevel`).
    let level = crate::writes::WriterLevel::now(check);
    let rebinding = crate::writes::Rebinding::of(check, &written, 1, &handed)?;
    // The opened parts are binders of the tuple type, entered in the scope
    // after the written names, the value and what is handed.
    let opened_from = depth + written.len() + 1 + handed.len();
    crate::signatures::tuple_type_driven(
        check,
        first + crosses.len(),
        |check, position, _| {
            let (name, type_, mark) = match position.checked_sub(first) {
                Some(index) => {
                    let at = crosses[index];
                    let crossing_type = check.elaboration.meetings[meeting]
                        .crossing
                        .as_ref()
                        .unwrap()[at]
                        .type_;
                    let mut replacing: Vec<(&Opening, Value)> = Vec::new();
                    for (group, members) in shared.iter().enumerate() {
                        for (of, part) in members {
                            if *of == at {
                                let value = check.elaboration.scope[opened_from + group].local;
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
                    let mark = check.elaboration.meetings[meeting]
                        .ends
                        .iter()
                        .filter_map(End::answers)
                        .next()
                        .and_then(|answers| {
                            let held = &answers[at];
                            held.path
                                .is_empty()
                                .then(|| check.elaboration.mark_of_local(held.local))?
                        });
                    (None, type_, mark)
                }
                None => fields[position],
            };
            let type_ = rebinding.written(check, type_, level, position)?;
            let name = name.map(|name| check.writer_mut().name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.elaboration.enter(None, local),
    )
}

/// What an end gives once its meeting is decided, where it stood: its
/// value alone, or the tuple of the current values of the names written,
/// its value, the opened parts as they are on its path, and the tokens
/// that cross.
pub(crate) fn give<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    given: Given,
    expected: Expected,
) -> Elab<Typed> {
    let Given {
        meeting,
        end,
        value,
    } = given;
    let (written, handed, shared, read, crosses, tuple) = {
        let meeting = &check.elaboration.meetings[meeting];
        let decided = meeting
            .decided
            .as_ref()
            .ok_or(luminus_kernel::Wrong::Malformed)?;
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
    match check.elaboration.meetings[meeting].ends[end] {
        // Its value is a statement before it, and the path ends there
        // with what it holds.
        End::Refuted => {
            return match value {
                EndValue::Named(_) => refuted(check, node, expected),
                EndValue::Part(_) => Err(luminus_kernel::Wrong::Malformed.into()),
            };
        }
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
            return crate::expression::checked(check, node, part, expected);
        }
        EndValue::Part(_) => return Err(luminus_kernel::Wrong::Malformed.into()),
    };
    if !tuple {
        let typed = check.variable(Fresh::NEW, value)?;
        return crate::expression::checked(check, node, typed, expected);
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
    let tokens: Vec<(Held, Vec<crate::casts::Along>)> =
        match &check.elaboration.meetings[meeting].ends[end] {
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
    crate::call::tupled(check, expected, count, |check, parameter| {
        let position = parameter.position;
        let after = position.saturating_sub(written.len() + 1);
        let part = if position < written.len() {
            crate::writes::current(check, written[position])?
        } else if position == written.len() {
            check.variable(Fresh::NEW, value)?
        } else if let Some(&one) = handed.get(after) {
            crate::loops::current_standing(check, one.origin)?
        } else if let Some(&part) = opened.get(after - handed.len()) {
            crate::unify::written_back(check, part, parameter.expected)?
        } else {
            let (held, steps) = &tokens[after - handed.len() - opened.len()];
            let token = crate::tokens::written(check, held)?;
            crate::casts::cast_along(check, node, token, steps)?
        };
        crate::expression::checked(check, node, part, parameter.expected)
            .map(crate::call::Answer::from)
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
) -> Vec<crate::casts::Along> {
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
pub(crate) fn refuted(check: &mut Elaborator<'_>, node: Node, expected: Expected) -> Elab<Typed> {
    match crate::statements::refuted_body(check, node, expected, true)? {
        Some(typed) => crate::expression::checked(check, node, typed, expected),
        None => Err(crate::statements::no_value(check, node)),
    }
}

/// What the tuple of a decided meeting opens into in front, after the
/// written names and the value: none for each opened part, and for each
/// token that crosses, the local it stands for where it is an outside
/// token read by a name.
pub(crate) fn opened_fields<'s>(
    check: &Elaborator<'s>,
    meeting: usize,
) -> Vec<Option<crate::loops::Handed<'s>>> {
    let run = &check.elaboration;
    let meeting = &run.meetings[meeting];
    let Some(decided) = meeting.decided.as_ref() else {
        return Vec::new();
    };
    let mut fields: Vec<Option<crate::loops::Handed<'s>>> =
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
                    .locals
                    .get(local)
                    .map(|&binder| run.binders[binder as usize].level as usize)
                    .and_then(|level| {
                        let name = run.scope.get(level)?.name?;
                        (run.find_depth(name) == Some(level)).then_some(name)
                    });
                Some(crate::loops::Handed {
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
    check: &mut Elaborator<'_>,
    node: Node,
    ends: Option<usize>,
) -> Elab<()> {
    let Some(ends) = ends else {
        return Ok(());
    };
    let Some(meeting) = check
        .elaboration
        .context
        .get::<crate::writes::Ends>(ends)
        .meeting()
    else {
        return Ok(());
    };
    decided_first(check, node, meeting)
}

/// A meeting whose join point takes no value used once: a call of it
/// reads whether it gives one from its result, and nothing crosses, so
/// the meeting is decided before the body of the join point
/// (`loops.rs`, `join_point`; `rows.rs`, a body several leaves take).
/// `join` is the type of the join point.
pub(crate) fn decided_unless_carried(
    check: &mut Elaborator<'_>,
    node: Node,
    meeting: usize,
    join: Value,
) -> Elab<()> {
    if matches!(check.takes_or_gives_used_once(join), Ok(true)) {
        return Ok(());
    }
    decided_first(check, node, meeting)
}

/// A meeting read where a call that comes back stands, before every end
/// is walked (`loops.rs`, `comes_back`): what the call gives is read
/// where it stands, so the meeting is decided over the ends walked so
/// far, as for a step that cannot wait, and each end walked after gives
/// its value or its tuple at the result decided (`decided_asked`). Where
/// no end fell through yet, nothing crosses. The answer is whether the
/// result is a tuple.
pub(crate) fn decided_where_read(
    check: &mut Elaborator<'_>,
    node: Node,
    meeting: usize,
) -> Elab<bool> {
    check.elaboration.meetings[meeting].read_early = true;
    if check.elaboration.meetings[meeting].crossing.is_none() {
        decided_first(check, node, meeting)?;
    }
    decide(check, node, meeting)
}

/// A meeting decided before its ends, with nothing crossing, where no end
/// walked yet fixed that a token crosses.
fn decided_first(check: &mut Elaborator<'_>, node: Node, meeting: usize) -> Elab<()> {
    // Where an end walked already fixed that tokens cross, what opens is
    // known only once every end is: it waits. Where it fixed that none
    // does, the result is what it will be.
    let at = &check.elaboration.meetings[meeting];
    if at.decided.is_some()
        || at
            .crossing
            .as_ref()
            .is_some_and(|crossing| !crossing.is_empty())
    {
        return Ok(());
    }
    check.elaboration.meetings[meeting].crossing = Some(Vec::new());
    decide(check, node, meeting).map(|_| ())
}

/// Where the rows read the type expected of a `match` for a scrutinee
/// that is no variable (`rows.rs`): the meeting of the part in work the
/// `match` at `node` ends is decided first where its value names the
/// scrutinee, so that the type read is the one its branches give.
pub(crate) fn decided_if_read(
    check: &mut Elaborator<'_>,
    node: Node,
    scrutinee: Value,
) -> Elab<()> {
    let Some(ends) = crate::writes::ends_at(check, node) else {
        return Ok(());
    };
    let Some(meeting) = check
        .elaboration
        .context
        .get::<crate::writes::Ends>(ends)
        .meeting()
    else {
        return Ok(());
    };
    let value = check.elaboration.meetings[meeting].value.type_();
    match check.occurs_in(value, scrutinee) {
        Ok(true) => {
            check.elaboration.meetings[meeting].abstracted = true;
            decided_before(check, node, Some(ends))
        }
        Ok(false) | Err(_) => Ok(()),
    }
}

/// Where the `match` at `node`, whose ends meet, is on a variable: the
/// variable, by which a part its ends leave different is read back
/// (`read_back`). A `match` that ends another part's ends tells nothing.
pub(crate) fn over(check: &mut Elaborator<'_>, node: Node, variable: luminus_kernel::Local) {
    let Some(ends) = crate::writes::ends_at(check, node) else {
        return;
    };
    let Some(meeting) = check
        .elaboration
        .context
        .get::<crate::writes::Ends>(ends)
        .meeting()
    else {
        return;
    };
    let at = &mut check.elaboration.meetings[meeting];
    if at.node == node && at.over.is_none() && at.ends.is_empty() {
        at.over = Some((variable, Vec::new()));
    }
}

/// The number of the constructor the variable a meeting is over is where
/// the walk stands, where the branches around it say.
fn constructor_here(check: &mut Elaborator<'_>, meeting: usize) -> Elab<Option<u32>> {
    let Some((variable, _)) = check.elaboration.meetings[meeting]
        .over
        .as_ref()
        .map(|(v, e)| (*v, e.len()))
    else {
        return Ok(None);
    };
    let type_ = check.local_type(variable);
    let Some((former, _)) = crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(None);
    };
    let Some((constructor, _)) = crate::shapes::called(
        check,
        crate::shapes::Stands::AsItStands,
        Value::Local(variable),
    )?
    else {
        return Ok(None);
    };
    let run = &check.elaboration;
    Ok(run
        .constructors(former.block, former.member)
        .and_then(|constructors| {
            constructors
                .iter()
                .position(|one| one.member == constructor.member)
        })
        .map(|number| number as u32))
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
fn read_back(
    check: &mut Elaborator<'_>,
    (node, meeting): (Node, usize),
    (at, path): &(usize, Opening),
) -> Elab<Option<Value>> {
    let Some((variable, on)) = check.elaboration.meetings[meeting].over.clone() else {
        return Ok(None);
    };
    let depth = check.elaboration.meetings[meeting].depth;
    let mut values: Vec<(u32, Value)> = Vec::new();
    for (end, number) in on.iter().enumerate() {
        if check.elaboration.meetings[meeting].ends[end]
            .answers()
            .is_none()
        {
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
    let count = match crate::shapes::called(check, crate::shapes::Stands::AsItStands, of)? {
        Some((former, _)) => check
            .elaboration
            .constructors(former.block, former.member)
            .map_or(0, <[_]>::len),
        _ => return Ok(None),
    };
    let environment = check.writer().environment_now();
    let mut branches = Vec::with_capacity(count);
    for number in 0..count as u32 {
        let Some(probe) = check.probe(of, Value::Local(variable), number, environment)? else {
            continue;
        };
        let bound = crate::cases::case_bound(check, &probe);
        check.unprobe(probe);
        let Some(&(_, value)) = values.iter().find(|(one, _)| *one == number) else {
            return Ok(None);
        };
        let Some(bound) = bound? else {
            return Ok(None);
        };
        branches.push(luminus_kernel::ProofCase {
            number,
            fields: bound.fields,
            hypotheses: bound.hypotheses,
            steps: Vec::new(),
            result: luminus_kernel::ProofPart::Value(value),
        });
    }
    let typed = check.written_typed(type_)?;
    let expected = check.as_expected(&typed)?;
    let (_, hole) = crate::expression::unknown_at(
        check,
        expected,
        at_node(node),
        crate::unknowns::Purpose::Made,
    )?;
    let hole = check.value(&hole)?;
    let Some(unknown) = check.waits_on(hole)? else {
        return Ok(None);
    };
    let cases = luminus_kernel::ProofPart::Cases {
        scrutinee: variable,
        motive: Box::new(luminus_kernel::ProofPart::Value(type_)),
        branches,
        over: None,
    };
    // The value, not the unknown: written in a branch where the variable
    // is that constructor, it is written for it (`luminus_kernel`,
    // `match_over_variable`).
    match check.solve_proof(unknown, &[], &[], &cases)? {
        Ok(()) => Ok(Some(check.force(hole)?)),
        Err(_) => Ok(None),
    }
}

/// Whether a decided meeting gives the tuple; a meeting not decided yet
/// is taken to.
pub(crate) fn gives_tuple(check: &Elaborator<'_>, meeting: usize) -> bool {
    check.elaboration.meetings[meeting]
        .decided
        .as_ref()
        .is_none_or(|decided| decided.tuple)
}

/// Whether a meeting is decided.
pub(crate) fn is_decided(check: &Elaborator<'_>, meeting: usize) -> bool {
    check.elaboration.meetings[meeting].decided.is_some()
}

/// The result of a loop's join point whose result is the meeting's: an
/// unknown under its binders, solved once the meeting is decided to what
/// it decides, written over the binders in place of the locals they
/// stand for (`writes.rs`, `Rebinding`).
pub(crate) fn read_under(
    check: &mut Elaborator<'_>,
    meeting: usize,
    (unknown, rebinding): (Unknown, crate::writes::Rebinding),
    (level, open): (crate::writes::WriterLevel, usize),
) {
    check.elaboration.meetings[meeting].inner.push(Inner {
        unknown,
        rebinding,
        level,
        open,
    });
}
