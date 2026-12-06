//! A `loop`, a function in a body that calls itself, and the jumps to
//! them (`language/values.md`, `loop`).
//!
//! **A loop** is a join point (`luminus_rules`, `join.rs`) bound in front
//! of its statement and called where it is written. Its binders are its
//! written variables, what it carries, and its invariants: it carries the
//! values used once around it that its body names and each local whose
//! type names one of those, a hypothesis among them, each found by the
//! local it stands for and not by its name (`luminus_checker_asking`, `heads.rs`, `Handed`), and the tokens the
//! search could take inside; its result is the tuple of the written
//! variables, its value and what it carries, which the statement in front
//! opens. The entry is a path of the loop: its invariants are found in
//! front of the statement before the body is walked, so a token one takes
//! is spent there and not carried, and the binder of each stands for what
//! the entry found (`entry_invariants`). A token a use on the path spent is asked of the search at a call
//! and at an end. A local with an address the loop writes is no written
//! variable: the value of its cell is one, erased, and the access to the
//! cell holds it (`with_cells`). An `unbounded` loop where code runs
//! carries what its thread owes with nothing owed, `Obligations(thread,
//! .Nil)` (`language/syntax.md`, May not end): an invariant with no name
//! the checker writes, of the type the search answered at the entry
//! (`owed_at_entry`), so the join point's type has the binder the rule
//! asks and each call finds it again; where no token answers, the loop is
//! written without it and the rule refuses it (LUS4018). A loop at an end
//! of another part gives that part's result only where it jumps to a loop around it; any other
//! is a value there, with a result of its own (`paths.rs`, `hands_on`).
//!
//! A join point, a loop and a label are handed the values used once that
//! their body reads and every local whose type names one handed, with a
//! name or with none, each found by the local it stands for (`luminus_checker_asking`, `heads.rs`,
//! `Handed`; `CheckerState::standing_for`), the dependents by an index of the scope
//! (`Dependents`). A loop's exits meet as the ends of a `match` do
//! (`meetings.rs`): its result is decided once its body is walked, the
//! result of its join point an unknown under its binders that the meeting
//! solves. A loop none of whose binders takes a value used once carries no
//! token and is decided before its body. Where a value it carries has a
//! type that is a former called on arguments, those arguments are parts
//! its head decides once the body is walked (`luminus_checker_asking`, `heads.rs`): each is an
//! unknown made outside the join point (`part_unknowns`), the join point
//! has one more erased binder, after its written variables, with a field
//! for each part (`opened_tuple`), and a call is a path that waits on the
//! head (`jumped`, `turned`).
//!
//! The rule of a call of a loop reads the class of the loop's result,
//! which, with no type expected, the first exit that names nothing bound
//! inside makes (`language/syntax.md`, A loop's type). A jump walked
//! before that exit waits for it, a step that ends its path
//! (`Step::Jump`, or `Step::Turn` where the loop has a head); the call
//! at the entry comes once every exit is walked, and presses it where
//! paths meet (`call_loop_at_entry`).
//!
//! **A call that comes back.** Where nothing runs, a call of a loop that
//! is no jump is the call of its join point at the current values,
//! opened in front of its statement as the loop's result is
//! (`comes_back`): the written variables are bound to what that run left,
//! and its value is the call's. So a loop there hands out every written
//! variable, and its fuel goes down at the call as at a jump. Nothing
//! runs in an erased position or in a tracked function (`Here::kind`,
//! which is also the kind of every join point). In a tracked function the
//! loop carries tokens, so its exits meet and its head may wait; the call
//! reads the loop's result where it stands, as a step that cannot wait
//! does: the head keeps every part and is decided there
//! (`heads::decided_where_read`), and so is the meeting of the exits, over
//! the exits walked before the call (`meetings::decided_where_read`).
//!
//! **A function in a body** whose body names `self` or its label is a join
//! point called with its binders. A join point of a loop or of such a
//! function, where the library gives a fuel, has one more binder, last,
//! its fuel (`measure.rs`).
//!
//! Time: for a loop, its body once, and O(its binders) at each call.
//! Space: one entry for each loop in work.

use luminus_checker_asking::heads::Handed;
use luminus_checker_state::checker::CheckAsked;
use luminus_checker_state::checker::Reading as _;
use luminus_diagnostics::{Code, Message};
use luminus_reduced::{Children, Name, Node, NodeKind, Postfix};
use luminus_rules::{BinderPart, DefaultPart, Expected, Fresh, Held, Typed, Value};

use crate::expression::{call_with, check_against};
use crate::functions::signatures::SourceBinders;
use crate::paths::labels::label;
use crate::walk::layer::Walking;
use crate::writes::{
    Ends, carried_operand, current, end_ends, ends_at, exit, hand_on, handed_out, mark_of, opened,
    places_of, read_after, type_of, under_binders, written_by, written_locals,
};
use luminus_checker_asking::function_drivers::Item;
use luminus_checker_asking::heads::Rebinding;
use luminus_checker_asking::heads::WriterLevel;
use luminus_checker_asking::heads::local_of;
use luminus_checker_asking::heads::{standing, standing_for};
use luminus_checker_asking::operands::Operand;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_tokens::checked::{stand_at, unknown_type};

/// A loop in work.
pub(crate) struct InWork<'s> {
    pub(crate) name: &'s str,
    /// The `loop` itself.
    pub(crate) node: Node,
    /// Its join point.
    join: luminus_rules::Local,
    /// The scope where its name came in: a local bound since hides it.
    pub(crate) depth: usize,
    /// The part whose result it gives, by the place of its frame (`luminus_checker_state`, `context.rs`).
    ends: usize,
    pub(crate) written: Vec<&'s str>,
    pub(crate) carried: Vec<Handed<'s>>,
    /// Its head, where something it carries has parts
    /// (`CheckerState::heads`).
    head: Option<usize>,
}

impl InWork<'_> {
    /// The scope where its name came in.
    pub(crate) fn depth(&self) -> usize {
        self.depth
    }

    /// The part whose result it gives, by the place of its frame (`luminus_checker_state`, `context.rs`).
    pub(crate) fn ends(&self) -> usize {
        self.ends
    }
}

/// Whether a local is an access to the cell of a local with an address.
/// What a loop hands out is decided where it begins, so the address is
/// read where the step stands, as `with_cells` compares it: a part of the
/// head of a loop around that it rests on is kept
/// (`language/values.md`, The carried type).
pub(crate) fn of_a_cell(check: &mut Walking<'_>, local: luminus_rules::Local) -> Stopping<bool> {
    let type_ = check.local_type(local);
    let Some(address) = luminus_checker_tokens::address::access_address(check, type_)? else {
        return Ok(false);
    };
    let at = luminus_checker_asking::heads::where_it_stands(check, |check| {
        Ok(check.settled_forced(address)?.local())
    })?;
    Ok(at.is_some_and(|at| crate::places::cells::cell_of(check, at).is_some()))
}

/// Whether a local of the scope holds a value used once.
/// What a loop carries is read where it begins, since its body is read
/// under it (`language/syntax.md`, Application, Unification).
// tidy(forces_wait decided_for_the_block): what a loop carries of the locals around it, read where
// the loop begins (`language/syntax.md`, Unification; `values.md`, `loop`, Tokens)
pub(crate) fn used_once(check: &mut Walking<'_>, local: luminus_rules::Local) -> Stopping<bool> {
    let mark = check.state.mark_of_local(local);
    let type_ = check.local_type(local);
    luminus_checker_tokens::stages::decided_for_the_block(check, |check| {
        Ok(matches!(
            check.held(mark, type_, Held::Linear).refused_as_none()?,
            Some(Held::Linear | Held::Tracked)
        ))
    })
}

/// The value of a local handed on where the walk stands, typed apart,
/// for a rule that places it.
pub(crate) fn current_standing<'s>(
    check: &mut Walking<'s>,
    origin: luminus_rules::Local,
) -> Stopping<Typed> {
    let local = standing_for(check, origin)?;
    Ok(luminus_rules::Typing::part_apart(check, |check| {
        check.variable(Fresh::NEW, local)
    })?)
}

/// The node a node of the statement in work stands in; none for its
/// root. O(1), beside the parents of the statement, read once.
pub(crate) fn parent_of(check: &mut Walking<'_>, node: Node) -> Option<Node> {
    let run = &mut check.below.state;
    let statement = run.statement();
    let (_, parents) = check
        .statement_walk
        .name_places
        .get_or_insert_with(|| places_of(statement));
    parents[node.index()]
}

/// What a jump is: a call of a loop in work, `name(...)`, or its
/// `name.break(...)`.
#[derive(Clone, Copy)]
pub(crate) struct Jump<'s> {
    /// Which loop in work, by the place of its frame (`luminus_checker_state`, `context.rs`).
    pub(crate) of: usize,
    pub(crate) breaks: bool,
    entries: Children<'s>,
    /// The expression of the jump, where a call that does not fit is
    /// blamed.
    call: Node,
}

/// Whether an expression is a jump.
pub(crate) fn is_jump(check: &Walking<'_>, node: Node) -> bool {
    jump(check, node).is_some()
}

/// The jump an expression is, where it is one: a call of a loop in work
/// whose body holds the expression outside every function written in
/// it, which a call of the loop would leave (`FunctionBody`).
pub(crate) fn jump<'s>(check: &Walking<'s>, node: Node) -> Option<Jump<'s>> {
    let statement = check.state.statement();
    let (primary, postfixes) = statement.expression(node).operand()?;
    let name = statement.expression(primary).name()?;
    let of = reached(check, statement.text(name))?;
    let postfixes: Vec<Postfix<'s>> = postfixes
        .map(|postfix| statement.postfix(postfix))
        .collect();
    match postfixes[..] {
        [Postfix::Call(entries)] => Some(Jump {
            of,
            breaks: false,
            entries,
            call: node,
        }),
        [Postfix::Break, Postfix::Call(entries)] => Some(Jump {
            of,
            breaks: true,
            entries,
            call: node,
        }),
        _ => None,
    }
}

/// The loop in work a name names whose body holds the walk outside every
/// function written in it, which a call of the loop would leave
/// (`FunctionBody`).
fn reached(check: &Walking<'_>, name: &str) -> Option<usize> {
    let of = loop_named(check, name)?;
    let crossed = check
        .frames
        .innermost::<FunctionBody>()
        .is_some_and(|(body, _)| body > of);
    (!crossed).then_some(of)
}

/// A call of a loop that is no jump, `name(...)` where nothing runs
/// (`language/values.md`, `loop`, Where nothing runs): it comes back. It
/// is the call of the loop's join point at the current values, opened in
/// front of its statement as the result of the loop is: the written
/// variables hold what that run left, and its value is the call's. None
/// where code runs, or the call is of no loop the walk is in.
pub(crate) fn comes_back<'s>(
    check: &mut Walking<'s>,
    node: Node,
    name: &str,
    postfixes: &[Postfix<'s>],
) -> Stopping<Option<Typed>> {
    let nothing_runs = check.position_here().nothing_runs();
    let ([only], true) = (postfixes, nothing_runs) else {
        return Ok(None);
    };
    let Some(entries) = only.call() else {
        return Ok(None);
    };
    let Some(of) = reached(check, name) else {
        return Ok(None);
    };
    let subject = check.subject();
    let (written, meeting) = {
        let context = &check.frames;
        let ends = context.get::<Ends>(context.get::<InWork>(of).ends);
        (ends.written.clone(), ends.meeting)
    };
    // The call gives the loop's result where it stands: the head and the
    // meeting of the exits are decided here, each over what was walked.
    let head = check.frames.get::<InWork>(of).head;
    if let Some(head) = head {
        crate::loops::loop_heads::decided_where_read(check, head)?;
    }
    if let Some(meeting) = meeting {
        crate::meetings::meeting::decided_where_read(check, node, meeting)?;
    }
    let call = match head {
        Some(head) => {
            let path = crate::loops::loop_heads::path(check, node, head)?;
            call_on_path(check, node, (head, path, Some(entries)))?
        }
        None => call_loop(check, node, of, Some(entries))?,
    };
    if !meeting.is_none_or(|meeting| crate::meetings::meeting::gives_tuple(check, meeting)) {
        return Ok(Some(call));
    }
    let after = match meeting {
        Some(meeting) => crate::meetings::meeting::opened_fields(check, meeting),
        None => Vec::new(),
    };
    opened(check, node, &subject, call, &written, &after).map(Some)
}

/// The loop in work a name names, where no local bound since hides it.
pub(crate) fn loop_named(check: &Walking<'_>, name: &str) -> Option<usize> {
    let run = &check.below.state;
    let (of, _) = check
        .frames
        .iter::<InWork>()
        .find(|(_, in_work)| in_work.name == name)?;
    match run.find_depth(name) {
        Some(depth) if depth >= check.frames.get::<InWork>(of).depth => None,
        _ => Some(of),
    }
}

/// The error of the name of a loop in an expression that is no jump at
/// an end: a call of it, or its `break`, comes back nowhere in code that
/// runs (LUS5002); the name is no value, and `break` is its only field
/// (LUS2011).
pub(crate) fn misplaced_name<'s>(
    check: &mut Walking<'s>,
    node: Node,
    postfixes: &[Postfix<'s>],
) -> Stop {
    match postfixes {
        [Postfix::Call(_), ..] | [Postfix::Break, Postfix::Call(_), ..] => not_a_jump(check, node),
        _ => check.state.error_found_by(
            Code::NoSuchField,
            "values.md#loop",
            at_node(node),
            Message::new(
                "the name of a loop is no value: it is called, `name()`, or left, `name.break(value)`",
            ),
        ),
    }
}

/// The error of a jump of a loop where it ends no path (LUS5002): a call
/// in code that runs, which comes back nowhere, or a `break` anywhere.
pub(crate) fn not_a_jump(check: &mut Walking<'_>, node: Node) -> Stop {
    let message = match !check.position_here().nothing_runs() {
        false => Message::new(
            "`name.break(...)` is a jump: it stands as the last expression, or the last statement, of a block that ends a path of the loop's body",
        ),
        true => Message::new(
            "a call of a loop and `name.break(...)` are jumps: each stands as the last expression, or the last statement, of a block that ends a path of the loop's body",
        ),
    };
    check.state.error_found_by(
        Code::LoopCallNotInTailPosition,
        "values.md#loop",
        at_node(node),
        message,
    )
}

/// What `name.break(...)` leaves its loop with: the one value, or none.
pub(crate) fn break_value(
    check: &mut Walking<'_>,
    node: Node,
    jump: Jump<'_>,
) -> Stopping<Option<Node>> {
    let statement = check.state.statement();
    let entries: Vec<Node> = jump.entries.collect();
    match entries[..] {
        [] => Ok(None),
        [entry] => Ok(Some(statement.entry(entry).value)),
        _ => Err(check.state.error(
            Code::WrongNumberOfArguments,
            at_node(node),
            Message::new("`break` leaves a loop with one value, or with none"),
        )),
    }
}

/// A jump at an end of a part in work: a call of the loop, at its
/// binders, or the tuple its exit gives, with the value of a `break`
/// named where the path closed (`paths.rs`).
pub(crate) fn jumped<'s>(
    check: &mut Walking<'s>,
    node: Node,
    jump: Jump<'s>,
    ends: usize,
    closed: crate::paths::path_end::Closed,
    expected: Expected,
) -> Stopping<Typed> {
    let gives = check.frames.get::<InWork>(jump.of).ends;
    // An end of a label's entry is an end of the part at whose end the
    // label's sequence stands.
    let mut at = ends;
    while at != gives {
        let Some((_, outer)) = check.frames.get::<Ends>(at).label else {
            return Err(not_a_jump(check, node));
        };
        at = outer;
    }
    if jump.breaks {
        // A `break` is said at itself where it makes no type.
        crate::writes::exit_tried(check, jump.call, gives)?;
        // The loop asks what its `break` gives (`language/values.md`,
        // `loop`): a block of no value there names it.
        let place = check.state.place(at_node(node));
        let asked = CheckAsked(Some((place, "values.md#loop")));
        return luminus_structures::setting::with(check, asked, |check| {
            match check.frames.get::<Ends>(gives).meeting {
                Some(meeting) => crate::meetings::meeting::broken(
                    check,
                    node,
                    (gives, meeting),
                    closed,
                    expected,
                ),
                None => exit(check, node, gives, closed, expected),
            }
        });
    }
    // A call of a loop stands where it is written.
    let node = jump.call;
    // A call of a loop whose head is not decided is a path of the head,
    // and waits for it (`luminus_checker_asking`, `heads.rs`).
    if let Some(head) = check.frames.get::<InWork>(jump.of).head
        && luminus_checker_asking::heads::waits(check, head)
        && let Some(on) = luminus_checker_asking::heads::waited_on(check, head)
    {
        let path = crate::loops::loop_heads::path(check, node, head)?;
        let step = crate::walk::steps::Step::Turn {
            node,
            head,
            path,
            entries: jump.entries,
            expected,
        };
        let placeholder =
            crate::walk::steps::postpone(check, step, Some(expected), on, at_node(node))?;
        let value = check.value(&placeholder)?;
        if let Some(at) = check.waits_on(value)? {
            luminus_checker_asking::heads::stands(check, head, path, at);
        }
        return Ok(placeholder);
    }
    // The rule of the call reads the class of the join point's result,
    // which the meeting of the exits, or an exit walked later, fixes: the
    // call waits for it, a step that ends its path.
    let (join, head) = {
        let in_work = check.frames.get::<InWork>(jump.of);
        (in_work.join, in_work.head)
    };
    let join_type = check.local_type(join);
    if let Some(on) = check.verdict_waits(join_type)? {
        let step = match head {
            Some(head) => crate::walk::steps::Step::Turn {
                node,
                head,
                path: crate::loops::loop_heads::path(check, node, head)?,
                entries: jump.entries,
                expected,
            },
            None => {
                let in_work = check.frames.get::<InWork>(jump.of);
                crate::walk::steps::Step::Jump {
                    node,
                    join,
                    written: in_work.written.clone(),
                    carried: in_work.carried.clone(),
                    entries: jump.entries,
                    expected,
                }
            }
        };
        return crate::walk::steps::postpone(check, step, Some(expected), on, at_node(node));
    }
    // A head a call that comes back decided already gives this call its
    // path at once.
    if let Some(head) = head {
        let path = crate::loops::loop_heads::path(check, node, head)?;
        return turned(check, node, (head, path, Some(jump.entries)), expected);
    }
    let typed = call_loop(check, node, jump.of, Some(jump.entries))?;
    luminus_checker_tokens::checked::checked(check, node, typed, expected)
}

/// A jump to a loop kept while the class of its join point's result
/// waited (`jumped`), taken up: the call of the join point at the current
/// values, as `call_loop` writes it, at the type expected of the end.
pub(crate) fn jump_taken_up<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (join, written, carried): (luminus_rules::Local, &[&'s str], &[Handed<'s>]),
    entries: Children<'s>,
    expected: Expected,
) -> Stopping<Typed> {
    let typed = call_join(
        check,
        node,
        (join, written, carried),
        (None, Vec::new()),
        Some(entries),
    )?;
    luminus_checker_tokens::checked::checked(check, node, typed, expected)
}

/// A call of a loop: its written variables and what it carries at their
/// current values, and its invariants as `entries` writes them, by name,
/// and found where they are left out.
fn call_loop<'s>(
    check: &mut Walking<'s>,
    node: Node,
    of: usize,
    entries: Option<Children<'s>>,
) -> Stopping<Typed> {
    let (join, written, carried) = {
        let in_work = &check.frames.get::<InWork>(of);
        (
            in_work.join,
            in_work.written.clone(),
            in_work.carried.clone(),
        )
    };
    call_join(
        check,
        node,
        (join, &written, &carried),
        (None, Vec::new()),
        entries,
    )
}

/// A call of a loop's join point: its written variables and what it
/// carries at their current values, the opened parts where it has them,
/// and its invariants as `entries` writes them, by name, and found where
/// they are left out.
fn call_join<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (join, written, carried): (luminus_rules::Local, &[&'s str], &[Handed<'s>]),
    (opened, answered): (
        Option<Operand>,
        Vec<luminus_checker_asking::heads::Answered>,
    ),
    entries: Option<Children<'s>>,
) -> Stopping<Typed> {
    // The loop asks that what each call hands its head be of the type
    // there (`language/values.md`, `loop`): a mismatch said at the call
    // names it, and so does the proof of a cast written for it.
    let place = check.state.place(at_node(node));
    let asked = CheckAsked(Some((place, "values.md#loop")));
    luminus_structures::setting::with(check, asked, |check| {
        join_called(
            check,
            node,
            (join, written, carried),
            (opened, answered),
            entries,
        )
    })
}

/// `call_join`, under the setting that names the loop.
fn join_called<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (join, written, carried): (luminus_rules::Local, &[&'s str], &[Handed<'s>]),
    (opened, answered): (
        Option<Operand>,
        Vec<luminus_checker_asking::heads::Answered>,
    ),
    entries: Option<Children<'s>>,
) -> Stopping<Typed> {
    let statement = check.state.statement();
    let given = written.len() + usize::from(opened.is_some());
    // A turn of a server loop gives the `Effects` it carries through
    // `progressed` (`servers.rs`).
    let server = match loop_depth(check, join) {
        Some(_) => crate::termination::servers::progressed_at(check, node, join, &answered)?,
        None => None,
    };
    let progressed = match &server {
        Some(crate::termination::servers::Turn::Progressed(turn)) => Some(turn),
        Some(crate::termination::servers::Turn::Owes) | None => None,
    };
    let mut operands = handed_operands(check, node, written, carried, &answered, progressed)?;
    if let Some(opened) = opened {
        operands.insert(written.len(), opened);
    }
    let waits = match progressed {
        Some(_) => false,
        None => waited_at(check, node, join, carried, &mut operands[given..])?,
    };
    for entry in entries.into_iter().flatten() {
        let entry = statement.entry(entry);
        if entry.name.is_none() {
            return Err(check.state.error(
                Code::WrongNumberOfArguments,
                at_node(entry.value),
                Message::new(
                    "a call of a loop gives an invariant by its name: the written variables go by themselves",
                ),
            ));
        }
    }
    let subject = check.subject();
    let function = check.variable(Fresh::NEW, join)?;
    let written = entries.map(|entries| (entries, crate::calls::entries::Callee::Counted));
    let called = call_with(check, node, function, subject, operands, written)?;
    let turn = match (waits, &server) {
        (true, _) => Some(luminus_checker_tokens::fuel::Turn::Waited),
        (false, Some(crate::termination::servers::Turn::Progressed(_))) => {
            Some(luminus_checker_tokens::fuel::Turn::Progressed)
        }
        (false, Some(crate::termination::servers::Turn::Owes)) => {
            Some(luminus_checker_tokens::fuel::Turn::Owes)
        }
        (false, None) => None,
    };
    if let Some(turn) = turn {
        crate::termination::measure::turn_at_last_call(check, join, turn);
    }
    Ok(called)
}

/// The place in the scope where the binders of a loop in work begin, by
/// its join point. O(the loops in work).
/// The argument at `argument` of the type of the binder of the value
/// carried at `carried` of a head, where the walk stands in its body: at
/// a log, the index at the head of the turn. None outside the body.
pub(crate) fn at_the_turn(
    check: &mut Walking<'_>,
    head: usize,
    carried: usize,
    argument: u32,
) -> Stopping<Option<Value>> {
    let (join, written) = {
        let at = &check.heads()[head];
        (at.join, at.written.len())
    };
    let Some(depth) = loop_depth(check, join) else {
        return Ok(None);
    };
    // The written variables, then the opened parts, then what is carried.
    let Some(entry) = check.state.scope().get(depth + written + 1 + carried) else {
        return Ok(None);
    };
    let type_ = check.local_type(entry.local);
    Ok(crate::meetings::meeting::part_at(check, type_, &[argument])?.map(|(value, _)| value))
}

fn loop_depth(check: &Walking<'_>, join: luminus_rules::Local) -> Option<usize> {
    check
        .frames
        .iter::<InWork>()
        .find(|(_, in_work)| in_work.join == join)
        .map(|(_, in_work)| in_work.depth)
}

/// Whether a call of a loop waits (`waits.rs`): the loop names the
/// signals it waits on, it carries an `Obligations`, and an observation
/// of one of them is in hand. Where it does, the operand of the
/// `Obligations` among `carried`, the operands of what it carries, is the
/// wait. O(what it carries), beside `waits::wait`.
fn waited_at<'s>(
    check: &mut Walking<'s>,
    node: Node,
    join: luminus_rules::Local,
    carried: &[Handed<'s>],
    operands: &mut [Operand],
) -> Stopping<bool> {
    let Some(depth) = loop_depth(check, join) else {
        return Ok(false);
    };
    let Some(signals) = crate::termination::waits::signals_of(check, depth)? else {
        return Ok(false);
    };
    for (at, &handed) in carried.iter().enumerate() {
        if !handed.token || handed.cell {
            continue;
        }
        let local = standing(check, handed)?;
        let type_ = check.local_type(local);
        let type_ = check.weak_head(type_)?;
        let is_obligations = match luminus_checker_asking::shapes::called(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            type_,
        )? {
            Some((mentioned, Some(_))) => mentioned.block.is_some_and(|block| {
                luminus_checker_state::roles::plays(
                    check,
                    block,
                    mentioned.member,
                    luminus_names::role_table::Role::Obligations,
                )
            }),
            _ => false,
        };
        if !is_obligations {
            continue;
        }
        let Some(slot) = operands.get_mut(at) else {
            return Ok(false);
        };
        let given = std::mem::replace(slot, Operand::LeftOut(node));
        return match crate::termination::waits::wait(check, node, signals, given)? {
            Ok(wait) => {
                *slot = wait;
                Ok(true)
            }
            Err(given) => {
                *slot = given;
                Ok(false)
            }
        };
    }
    Ok(false)
}

/// The operand of the opened parts of a loop's head on a path: the tuple
/// of their values there, at the entry where `path` is none; left out
/// where a value is missing, so that the call says what is wrong.
fn opened_operand(check: &Walking<'_>, node: Node, head: usize, path: Option<usize>) -> Operand {
    let values: Option<Vec<Value>> =
        luminus_checker_asking::heads::opened_values(check, head, path)
            .into_iter()
            .collect();
    match values {
        Some(values) => Operand::Values { node, values },
        None => Operand::LeftOut(node),
    }
}

/// A call of a loop taken up once its head is decided (`steps.rs`,
/// `Step::Turn`): the call of its join point with the opened parts of
/// its path.
pub(crate) fn turned<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (head, path, entries): (usize, usize, Option<Children<'s>>),
    expected: Expected,
) -> Stopping<Typed> {
    let typed = call_on_path(check, node, (head, path, entries))?;
    luminus_checker_tokens::checked::checked(check, node, typed, expected)
}

/// The call of a loop's join point on a path of its decided head: the
/// opened parts and the tokens that answered there.
fn call_on_path<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (head, path, entries): (usize, usize, Option<Children<'s>>),
) -> Stopping<Typed> {
    let (join, written, carried) = {
        let at = &check.heads()[head];
        (at.join, at.written.clone(), at.carried.clone())
    };
    let opened = opened_operand(check, node, head, Some(path));
    let answered = luminus_checker_asking::heads::answers(check, head, path);
    call_join(
        check,
        node,
        (join, &written, &carried),
        (Some(opened), answered),
        entries,
    )
}

/// A `loop` (`language/values.md`, `loop`): its join point bound in front
/// of the statement, and its call. `expected` is the type of its value.
pub(crate) fn loop_<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (name, invariants, unbounded, body): (Name, Option<Children<'s>>, bool, Node),
    expected: Option<Expected>,
) -> Stopping<Typed> {
    let subject = check.subject();
    let statement = check.state.statement();
    let text = statement.text(name);
    // The written variables are the locals around it the body writes.
    let written = written_locals(check, node)?;
    // The entry is a path of the loop's head: its invariants are found
    // before the body, and a token one takes is spent there, so the loop
    // does not carry it.
    let mut invariants: Vec<Item> = invariants.into_iter().flatten().map(Item::Binder).collect();
    // An `unbounded` loop where code runs carries what its thread owes
    // with nothing owed, found at its entry as an invariant is.
    let owed = match unbounded {
        true => owed_at_entry(check, node)?,
        false => None,
    };
    if let Some((type_, _)) = &owed {
        invariants.push(Item::Stated(node, *type_));
    }
    let found_owed = owed.map(|(_, held)| held);
    let entry = entry_invariants(check, node, &written, &invariants, found_owed.as_ref())?;
    // An invariant's name hides the local of that name around the loop.
    let mut bound = written.clone();
    let statement = check.state.statement();
    for item in &invariants {
        if let Some((name, _)) = statement.binder(item.node()).bound() {
            bound.push(statement.text(name));
        }
    }
    let named = named_in(check, body, &bound);
    // A written variable is a binder of the loop's own, neither opened
    // nor carried.
    let written_locals: Vec<luminus_rules::Local> = written
        .iter()
        .filter_map(|name| local_of(check, name).map(|(local, _)| local))
        .collect();
    opened_at_entry(check, &named, &written_locals)?;
    let mut carried = handed_locals(check, named, &[], &bound, Some(&written_locals))?;
    if let Some(entry) = &entry {
        carried
            .retain(|handed| handed.origin != entry.whole && !entry.found.contains(&handed.origin));
    }
    let carried = with_cells(check, node, carried)?;
    // What the loop hands out is what is read after it. Where nothing
    // runs a call of it may come back, after which every written
    // variable is read (`comes_back`).
    let handed_written = match check.position_here().nothing_runs() {
        true => written.clone(),
        false => read_after(check, node, &written)?,
    };
    let handed = (handed_written, handed_out(check, node, &carried)?);
    // At an end of another part a loop that jumps to a loop around it
    // gives that part's result, as its jumps do; any other is a value
    // there, with a result of its own (`paths.rs`, `hands_on`).
    let inherited = ends_at(check, node).filter(|_| calls_a_loop(check, body));
    // Anywhere else, one that jumps to a loop around it is the entry of a
    // label (`label`).
    if inherited.is_none() && calls_a_loop(check, body) {
        return label(check, node, expected);
    }
    // Its exits meet as the ends of a `match` do (`meetings.rs`): what
    // comes back of the tokens it carries, and of those its body makes, is
    // decided once its body is walked. A value used once read after it by
    // a name, no token, comes back by that name.
    let named: Vec<Handed<'s>> = handed
        .1
        .iter()
        .copied()
        .filter(|handed| !handed.token && !handed.cell)
        .collect();
    // The part in work the loop's end ends: one around it, or its own,
    // which it ends once its body is walked.
    let (ends, own_ends, own) = match inherited {
        Some(ends) => (ends, None, None),
        None => {
            let value = match expected {
                Some(expected) => expected,
                None => {
                    let typed = unknown_type(check, at_node(node))?;
                    let value = check.value(&typed)?;
                    if let Some(unknown) = check.waits_on(value)? {
                        luminus_checker_state::checker::unknowns(check)
                            .entry_mut(unknown)
                            .role =
                            luminus_checker_state::unknowns::Purpose::LoopValue { at_exit: false };
                    }
                    check.as_expected(&typed)?
                }
            };
            let (meeting, result) = crate::meetings::meeting::begin(
                check,
                node,
                (handed.0.clone(), named.clone()),
                value,
            )?;
            let depth = check.state.scope().len();
            let own_ends = crate::writes::ends_begun(
                check,
                Ends {
                    result,
                    written: handed.0.clone(),
                    carried: named.clone(),
                    value: value.type_(),
                    label: None,
                    depth,
                    meeting: Some(meeting),
                    tails: Vec::new(),
                },
            );
            (own_ends.place(), Some(own_ends), Some((value, meeting)))
        }
    };
    let walked = join_point(
        check,
        node,
        (text, ends),
        (&written, &carried),
        (&invariants, entry.as_ref()),
        unbounded,
        body,
    );
    let walked = walked.and_then(|join| {
        // What its exits give is decided before the entry calls it.
        let tuple = match own {
            Some((_, meeting)) => crate::meetings::meeting::decide(check, node, meeting)?,
            None => false,
        };
        let found = entry.as_ref().map_or(&[][..], |entry| &entry.found[..]);
        let call = call_loop_at_entry(check, node, join, (&written, &carried), found)?;
        Ok((call, tuple))
    });
    if let Some(own_ends) = own_ends {
        end_ends(check, own_ends)?;
    }
    let (call, tuple) = walked?;
    let Some((value, meeting)) = own else {
        // The call is the end itself.
        return match expected {
            Some(expected) => luminus_checker_tokens::checked::checked(check, node, call, expected),
            None => Ok(call),
        };
    };
    if !tuple {
        return luminus_checker_tokens::checked::checked(check, node, call, value);
    }
    let after = crate::meetings::meeting::opened_fields(check, meeting);
    let opened = opened(check, node, &subject, call, &handed.0, &after)?;
    // The value comes out at the type its field states, which fits the
    // one expected, waiting where an unknown does.
    luminus_checker_tokens::checked::checked(check, node, opened, value)
}

/// The join point of a loop, bound in front of the statement in work.
/// The answer is the loop in work, popped, with its join point.
// tidy(decides write_in_front): a loop's join point, which hands in no part
fn join_point<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (name, ends): (&'s str, usize),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    invariants: (&[Item], Option<&Entry>),
    unbounded: bool,
    body: Node,
) -> Stopping<InWork<'s>> {
    let in_front =
        luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
            let statement = writing.statement.clone();
            luminus_checker_tokens::in_front::write_in_front(check, statement, (), |check, ()| {
                join_in(
                    check,
                    writing,
                    node,
                    (name, ends),
                    (written, carried),
                    invariants,
                    unbounded,
                    body,
                )
            })
        });
    let luminus_checker_tokens::in_front::InFront::Written(outcome) = in_front else {
        return Err(crate::front::bound_in_front::no_statement_takes(
            check,
            node,
            "a loop where no statement stands in front",
            "values.md#loop",
        ));
    };
    outcome
}

#[expect(clippy::too_many_arguments, reason = "the parts of a loop")]
fn join_in<'s>(
    check: &mut Walking<'s>,
    writing: &mut luminus_checker_tokens::in_front::Writing<'s>,
    node: Node,
    (name, ends): (&'s str, usize),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (invariants, entry): (&[Item], Option<&Entry>),
    unbounded: bool,
    body: Node,
) -> Stopping<InWork<'s>> {
    // A loop that may end has a fuel, last, whose measure is found once
    // its body is walked (`measure.rs`).
    let fueled = !unbounded && crate::termination::measure::available(check);
    let result = check.frames.get::<Ends>(ends).result;
    // Where its exits meet and what crosses is not decided yet, its result
    // is decided with the meeting, and read under its binders.
    let meeting = check
        .frames
        .get::<Ends>(ends)
        .meeting
        .filter(|&meeting| !crate::meetings::meeting::is_decided(check, meeting));
    writing.reserve(check, 1);
    let interned = check.rules.name(name);
    // A join point is code of the function around it, and of its kind
    // where it stands.
    let kind = check.position_here().kind();
    let mut made = None;
    let fuel = fueled.then_some(&mut made);
    let declaring = check.join_begins(Fresh::NEW, Some(interned));
    let parts = (kind, node);
    let (signature, opened, head_parts) = signature(
        check,
        parts,
        (written, carried),
        (invariants, entry),
        (result.type_(), meeting),
        fuel,
    )?;
    let layout = Layout {
        written: written.len(),
        opened: opened.is_some(),
        carried: carried.len(),
        invariants: invariants.len(),
        fueled,
    };
    let (binding, awaited) = declaring.answer(check, &mut writing.sequence, signature)?;
    // A loop none of whose binders takes a value used once carries no
    // token: nothing crosses its exits.
    if let Some(meeting) = check.frames.get::<Ends>(ends).meeting {
        let join = binding.expected().type_();
        crate::meetings::meeting::decided_unless_carried(check, node, meeting, join)?;
    }
    // Where what it carries has parts, its head decides them once the
    // body is walked (`luminus_checker_asking`, `heads.rs`).
    let head = opened.map(|opened| {
        let made = (binding.name(), written.to_vec(), carried.to_vec());
        let head = luminus_checker_asking::heads::Head::new(node, made, Some(opened), head_parts);
        check.push_head(head)
    });
    // The join point is a name of the sequence with no name of the
    // source: the loop's name is in scope in its body alone.
    check.state.enter(None, binding.name());
    let in_work = InWork {
        name,
        node,
        join: binding.name(),
        depth: check.state.scope().len(),
        ends,
        written: written.to_vec(),
        carried: carried.to_vec(),
        head,
    };
    // The fuel outlives the frame: `measure::ends` reads it after the
    // body.
    let fuel = made.map(|made| {
        crate::termination::measure::begins(check, binding.name(), layout.fuel_at(), made)
    });
    let (in_work, function) = crate::walk::layer::framed(check, in_work, |check, _| {
        let inside = check.state.scope().len();
        let level = WriterLevel::now(check);
        let source = SourceBinders::new(check, invariants);
        let expected = binding.expected();
        let rebinding = Rebinding::of(check, written, layout.opened, carried)?;
        luminus_checker_asking::function_drivers::function_driven(
            check,
            (expected, Some(awaited)),
            Some(kind),
            layout.count(),
            |check, position| match layout.place(position) {
                Place::Written(at) => Some(check.rules.name(written[at])),
                Place::Carried(at) => carried[at].name.map(|name| check.rules.name(name)),
                Place::Opened | Place::Fuel => None,
                Place::Invariant(at) => source.name(check, at),
            },
            |check, position, local, mark| match layout.place(position) {
                // A written variable stands for the local around the
                // loop it was written from, which the entry takes once
                // the body is walked: inside, that local is no token of
                // its own that a loop within could carry.
                Place::Written(at) => match rebinding.stood_for(at) {
                    Some(outside) => {
                        let origin = check.state.origin_of(outside);
                        check
                            .state
                            .enter_standing_for(Some(written[at]), local, mark, origin);
                    }
                    None => check.state.enter_marked(Some(written[at]), local, mark),
                },
                Place::Carried(at) if !carried[at].cell => {
                    let origin = carried[at].origin;
                    check
                        .state
                        .enter_standing_for(carried[at].name, local, mark, origin);
                }
                Place::Carried(at) => check.state.enter_marked(carried[at].name, local, mark),
                Place::Opened => check.state.enter_own(local, mark),
                Place::Fuel => {
                    crate::termination::measure::binder_entered(check, local);
                    check.state.enter_own(local, mark);
                }
                // An invariant stands for what the entry found, which the
                // search inside does not offer.
                Place::Invariant(at) => {
                    let origin = entry.and_then(|entry| entry.found.get(at).copied());
                    source.bound_for(check, at, local, origin);
                }
            },
            // The body ends the part whose result the loop gives, and reads
            // the binders in place of the locals they stand for. Once it is
            // walked, its head is decided and the calls that wait on it go on.
            |check, _, asked| {
                hand_on(check, body, ends);
                if let Some(head) = head {
                    let binders: Vec<luminus_rules::Local> = check.state.scope()
                        [inside..=inside + layout.written]
                        .iter()
                        .map(|entry| entry.local)
                        .collect();
                    let reads = (rebinding.clone(), level, layout.given());
                    luminus_checker_asking::heads::enters(check, head, reads, &binders);
                }
                under_binders(check, (&rebinding, level), |check| {
                    luminus_checker_tokens::in_front::body(check, (asked, Some(ends)), |check| {
                        let walked = self::body(check, body, asked)?;
                        if let Some(head) = head {
                            crate::loops::loop_heads::decide(check, head)?;
                        }
                        Ok(walked)
                    })
                })
            },
        )
    })?;
    let function = match function {
        Ok(function) => function,
        Err(stop) => {
            if let Some(fuel) = fuel {
                crate::termination::measure::given_up(check, fuel)?;
            }
            return Err(stop);
        }
    };
    let calls = check.join_calls()?;
    let place = check.state.place(at_node(node));
    let mut waits = false;
    let order = match (unbounded, fuel) {
        (_, Some(fuel)) => {
            let what = crate::termination::measure::Recursion::Loop;
            crate::termination::measure::ends(check, fuel, &calls, place, what).map(|(order, waited)| {
                waits = waited;
                Some(order)
            })
        }
        (true, None) => Ok(None),
        (false, None) => match luminus_checker_state::termination::join_order(&calls, place) {
            Some(order) => Ok(Some(order)),
            None => Err(check.state.error_found_by(
                Code::CannotProveItEnds,
                "values.md#loop",
                at_node(node),
                Message::new(
                    "cannot prove that this loop ends: no written variable is a piece of what it held at the head of the turn at every call; write a `fuel`, or `unbounded`",
                ),
            )),
        },
    };
    let order = match order {
        Ok(order) => order,
        Err(stop) => {
            // The statement is written as one that may not end, so the
            // sequence stays whole; the error refuses it.
            join_ended(check, &mut writing.sequence, binding, function, None)?;
            return Err(stop);
        }
    };
    // What the statement says of how the loop ends stands at the loop.
    stand_at(check, at_node(node));
    let ended = join_ended(
        check,
        &mut writing.sequence,
        binding,
        function,
        order.as_deref(),
    );
    match ended {
        // The rules take a call that waits as a turn that waits only
        // where the signals it waits on read no binder of the loop: a
        // loop names them at its entry (`waits.rs`).
        Err(Stop::Refusal(refused))
            if waits
                && matches!(
                    refused.refusal(),
                    luminus_rules::Refusal::Wrong(luminus_rules::Wrong::Recursion)
                ) =>
        {
            return Err(check.state.error_found_by(
                Code::CannotProveItEnds,
                "values.md#loop",
                at_node(node),
                Message::new(
                    "cannot prove that this loop ends: a turn waits on one of the signals the loop names at its entry, and the signals its list names read what the loop writes: name them by values bound before the loop",
                ),
            ));
        }
        ended => ended?,
    };
    Ok(in_work)
}

/// The end of the rule of a statement that binds a join point, driven:
/// its function compared with its type, then the statement ended
/// (`luminus_rules`, `join.rs`). The answer is the name.
pub(crate) fn join_ended(
    check: &mut Walking<'_>,
    sequence: &mut luminus_rules::InAttempt<luminus_rules::Sequence>,
    binding: luminus_rules::InAttempt<luminus_rules::JoinBinding>,
    function: Typed,
    order: Option<&[u32]>,
) -> Stopping<Value> {
    let walked = binding.function(check, function)?;
    let walked = luminus_checker_asking::unify::next(check, walked)?;
    Ok(walked.ends(check, sequence, order)?)
}

/// The places of a loop's binders (`language/values.md`, `loop`, The
/// translation): its written variables, the binder of its opened parts
/// where something it carries has parts (`luminus_checker_asking`, `heads.rs`), what it carries, its
/// invariants and its fuel.
#[derive(Clone, Copy)]
struct Layout {
    written: usize,
    opened: bool,
    carried: usize,
    invariants: usize,
    fueled: bool,
}

/// What a binder of a loop's join point is.
#[derive(Clone, Copy)]
enum Place {
    Written(usize),
    Opened,
    Carried(usize),
    Invariant(usize),
    Fuel,
}

impl Layout {
    /// The binders a call gives before its invariants.
    fn given(self) -> usize {
        self.written + usize::from(self.opened) + self.carried
    }

    fn fuel_at(self) -> usize {
        self.given() + self.invariants
    }

    fn count(self) -> usize {
        self.fuel_at() + usize::from(self.fueled)
    }

    fn place(self, position: usize) -> Place {
        let opened = usize::from(self.opened);
        if position < self.written {
            Place::Written(position)
        } else if self.opened && position == self.written {
            Place::Opened
        } else if position < self.given() {
            Place::Carried(position - self.written - opened)
        } else if position < self.fuel_at() {
            Place::Invariant(position - self.given())
        } else {
            Place::Fuel
        }
    }
}

/// A value a loop carries whose type has parts the head decides
/// (`luminus_checker_asking`, `heads.rs`): its place among what is carried, the arguments of its
/// type at the entry, their types, the written variables whose value at
/// the entry each is, and which are parts: every argument that is no
/// type, the address and the part among them (`language/syntax.md`,
/// Where paths meet, where only the former of a token is never opened).
/// One that is a type is not one yet: it stays as the entry wrote it,
/// over the binders, so one the entry wrote over written variables
/// follows them.
struct Parted<'s> {
    index: usize,
    arguments: Vec<Value>,
    types: Vec<Value>,
    follows: Vec<luminus_checker_asking::heads::Follows<'s>>,
    parts: Vec<bool>,
    /// For each argument, the log its former declares there, if any: the
    /// part is then what the turns add to the index at the entry
    /// (`luminus_checker_asking`, `heads.rs`, `Part::log`).
    logs: Vec<Option<luminus_checker_asking::log_entries::Log>>,
}

impl Parted<'_> {
    /// The argument at `position` of the carried type over the binders,
    /// given its part there: the part itself, or at a log the index at
    /// the entry joined with it, since a log only grows.
    fn argument_of(
        &self,
        check: &mut Walking<'_>,
        position: usize,
        part: Value,
    ) -> Stopping<Value> {
        match self.logs[position] {
            Some(log) => luminus_checker_asking::log_entries::joined(
                check,
                &log,
                self.arguments[position],
                part,
            ),
            None => Ok(part),
        }
    }
}

/// The values a loop carries whose types have parts (`Parted`): each token
/// in a loop that runs whose type at the entry is a former, a constructor
/// or a declared member called on arguments. The value of a
/// cell, and the access that holds it, have none: the value is a written
/// variable of its own (`with_cells`).
fn parted<'s>(
    check: &mut Walking<'s>,
    kind: luminus_rules::terms::Kind,
    written: &[&'s str],
    carried: &[Handed<'s>],
) -> Stopping<Vec<Parted<'s>>> {
    if kind == luminus_rules::terms::Kind::Erased {
        return Ok(Vec::new());
    }
    let mut parted = Vec::new();
    for (index, &handed) in carried.iter().enumerate() {
        if handed.cell
            || index
                .checked_sub(1)
                .is_some_and(|before| carried[before].cell)
        {
            continue;
        }
        // A value used once that is no token is the binder itself at every
        // call, since the body takes it only on a path that leaves: its
        // type never differs there.
        if !handed.token {
            continue;
        }
        let local = standing(check, handed)?;
        let type_ = check.local_type(local);
        let Some(arguments) = luminus_checker_asking::heads::arguments(check, type_)? else {
            continue;
        };
        let types = luminus_checker_asking::heads::argument_types(check, type_, &arguments)?;
        let declared = luminus_checker_asking::log_entries::logs_of(check, type_)?;
        let mut follows = Vec::with_capacity(arguments.len());
        let mut parts = Vec::with_capacity(arguments.len());
        let mut logs = Vec::with_capacity(arguments.len());
        for (position, (&argument, &of)) in arguments.iter().zip(&types).enumerate() {
            let log = declared
                .iter()
                .find(|log| log.position == position)
                .copied();
            // What the turns add starts as the unit.
            let start = log.map_or(argument, |log| log.unit());
            follows.push(followed(check, written, start, of)?);
            parts.push(check.settled_head(of)?.sort_parts().is_none());
            logs.push(log);
        }
        if parts.iter().any(|&part| part) {
            parted.push(Parted {
                index,
                arguments,
                types,
                follows,
                parts,
                logs,
            });
        }
    }
    Ok(parted)
}

/// The written variables whose value where the walk stands is `value`,
/// of the type `of`, in the order of their bindings: one of that type, or
/// one whose number through the view of its type it is.
// tidy(decides converts_with_parts_open): the written variables a part of a head may follow, its
// candidates
fn followed<'s>(
    check: &mut Walking<'s>,
    written: &[&'s str],
    value: Value,
    of: Value,
) -> Stopping<luminus_checker_asking::heads::Follows<'s>> {
    let mut follows = Vec::new();
    for &name in written {
        let Some((local, _)) = local_of(check, name) else {
            continue;
        };
        let type_ = type_of(check, name)?;
        if check.converts_with_parts_open(type_, of)? {
            if check.converts_with_parts_open(local.into(), value)? {
                follows.push((name, local.into(), None));
            }
            continue;
        }
        let Some(view) = luminus_checker_asking::views::view_of(check, type_)? else {
            continue;
        };
        if !check.converts_with_parts_open(view.system, of)? {
            continue;
        }
        let callee = luminus_rules::Callee::Field(view.view, 0);
        let number = luminus_checker_asking::unify::applied(check, callee, &[local.into()])?.0;
        if check.converts_with_parts_open(number, value)? {
            follows.push((name, local.into(), Some(view)));
        }
    }
    Ok(follows)
}

/// The tuple type of the parts of what a loop carries, each erased, at
/// its type at the entry: the type of its opened binder (`luminus_checker_asking`, `heads.rs`).
fn opened_tuple(check: &mut Walking<'_>, types: &[Value]) -> Stopping<Value> {
    let typed = luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            Ok(BinderPart {
                name: None,
                mark: Some(luminus_rules::terms::Class::Ghost),
                constant: false,
                type_: check.written_typed(types[position])?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.state.enter(None, local),
    );
    Ok(check.value(&typed?)?)
}

/// The unknowns of the parts of a value a loop carries (`luminus_checker_asking`, `heads.rs`), made
/// in the scope around the loop, before its binders: each a function of
/// the written variables and the opened binder, of the type of its place
/// in the former, so the signature reads it applied to its binders and
/// the body to its own, a Miller pattern either way. A join point's
/// function is typed under its own name, a level past its type: an
/// unknown made among the binders of the type would be read in the body
/// at shifted levels, which nothing can solve another unknown to. The
/// answer is, for each argument, the unknown and its value.
fn part_unknowns(
    check: &mut Walking<'_>,
    node: Node,
    written: &[&str],
    (type_, opened): (Value, Value),
    parted: &Parted<'_>,
) -> Stopping<Vec<Option<(luminus_rules::terms::Unknown, Value)>>> {
    let forced = check.force(type_)?;
    let Some(declared) = check.head_type(forced)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let rebinding = Rebinding::of(check, written, false, &[])?;
    let mut made: Vec<Option<(luminus_rules::terms::Unknown, Value)>> =
        Vec::with_capacity(parted.parts.len());
    for &part in &parted.parts {
        if !part {
            made.push(None);
            continue;
        }
        let depth = check.state.scope().len();
        let level = WriterLevel::now(check);
        let typed = luminus_checker_asking::function_drivers::function_type_driven(
            check,
            written.len() + 1,
            Some(luminus_rules::terms::Kind::Erased),
            (None, None),
            |check, position, _| {
                let type_ = match written.get(position) {
                    Some(name) => {
                        let type_ = type_of(check, name)?;
                        rebinding.written(check, type_, level, position)?
                    }
                    None => check.written_typed(opened)?,
                };
                Ok::<_, Stop>(BinderPart {
                    name: None,
                    mark: Some(luminus_rules::terms::Class::Ghost),
                    constant: false,
                    type_,
                })
            },
            |_, _, _, _| Ok(DefaultPart::Written),
            |check, _, local| check.state.enter(None, local),
            // The type of its place, given the arguments before it as they
            // read over these binders: a part applied to them, any other
            // as the entry wrote it.
            |check, _| {
                let binders: Vec<Value> = check.state.scope()[depth..]
                    .iter()
                    .map(|entry| Value::from(entry.local))
                    .collect();
                let mut telescope = check.telescope(declared)?;
                for (at, before) in made.iter().enumerate() {
                    let argument = match before {
                        Some((_, part)) => {
                            let callee = luminus_rules::Callee::Value(*part);
                            let applied =
                                luminus_checker_asking::unify::applied(check, callee, &binders)?.0;
                            parted.argument_of(check, at, applied)?
                        }
                        None => {
                            let entry = parted.arguments[at];
                            let typed = rebinding.written(check, entry, level, written.len())?;
                            check.value(&typed)?
                        }
                    };
                    luminus_checker_asking::unify::give_fitted(check, &mut telescope, argument)?;
                }
                let type_ = check.parameter(&telescope)?;
                Ok(check.written_typed(type_)?)
            },
        );
        let expected = check.as_expected(&typed?.0)?;
        let (unknown, hole) = luminus_checker_asking::unify::unknown_at(
            check,
            expected,
            at_node(node),
            luminus_checker_state::unknowns::Purpose::Made,
        )?;
        let hole = check.value(&hole)?;
        made.push(Some((unknown, hole)));
    }
    Ok(made)
}

/// The function type of a loop's join point (`Layout`): its written
/// variables at their types, the binder of its opened parts, whose type is
/// an unknown, what it carries, each value with parts at its former on
/// an unknown for each, its invariants as the entry read them, to its
/// result. The answer is the type, and the parts with the opened binder
/// where it has them.
#[allow(clippy::type_complexity)]
fn signature<'s>(
    check: &mut Walking<'s>,
    (kind, node): (luminus_rules::terms::Kind, Node),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (invariants, entry): (&[Item], Option<&Entry>),
    (result, meeting): (Value, Option<usize>),
    mut fuel: Option<&mut Option<luminus_checker_tokens::fuel::Made>>,
) -> Stopping<(
    Typed,
    Option<(luminus_rules::Local, luminus_rules::terms::Unknown)>,
    Vec<luminus_checker_asking::heads::Part<'s>>,
)> {
    let parted = parted(check, kind, written, carried)?;
    let layout = Layout {
        written: written.len(),
        opened: !parted.is_empty(),
        carried: carried.len(),
        invariants: invariants.len(),
        fueled: fuel.is_some(),
    };
    let mut types: Vec<(Value, Option<luminus_rules::terms::Class>)> =
        Vec::with_capacity(written.len());
    for name in written {
        types.push((type_of(check, name)?, mark_of(check, name)));
    }
    let rebinding = Rebinding::of(check, written, layout.opened, carried)?;
    let depth = check.state.scope().len();
    let level = WriterLevel::now(check);
    let mut marks = Vec::with_capacity(carried.len());
    for index in 0..carried.len() {
        marks.push(handed_type(check, carried, index, (depth, layout.given()))?.1);
    }
    let source = SourceBinders::new(check, invariants);
    let opened = std::cell::Cell::new(None);
    // The opened binder holds a field for every part, at its type at the
    // entry; the parts of each value carried are made in the scope around
    // the loop, and so is what its calls wait on.
    let opened_type = match layout.opened {
        true => {
            let types: Vec<Value> = parted
                .iter()
                .flat_map(|one| {
                    one.types
                        .iter()
                        .zip(&one.parts)
                        .filter(|(_, part)| **part)
                        .map(|(type_, _)| *type_)
                })
                .collect();
            Some(opened_tuple(check, &types)?)
        }
        false => None,
    };
    let gate = match layout.opened {
        true => {
            let typed = unknown_type(check, at_node(node))?;
            let value = check.value(&typed)?;
            check.waits_on(value)?
        }
        false => None,
    };
    let mut parts: Vec<luminus_checker_asking::heads::Part<'s>> = Vec::new();
    let mut made: Vec<Vec<Option<Value>>> = Vec::with_capacity(parted.len());
    for one in &parted {
        let Some(opened_type) = opened_type else {
            break;
        };
        let local = standing(check, carried[one.index])?;
        let type_ = check.local_type(local);
        let unknowns = part_unknowns(check, node, written, (type_, opened_type), one)?;
        let mut values = Vec::with_capacity(unknowns.len());
        for (argument, made) in unknowns.into_iter().enumerate() {
            let Some((unknown, value)) = made else {
                values.push(None);
                continue;
            };
            let log = one.logs[argument].map(|log| (log, one.arguments[argument]));
            parts.push(luminus_checker_asking::heads::Part {
                carried: one.index,
                argument: argument as u32,
                unknown,
                type_: one.types[argument],
                entry: log.map_or(one.arguments[argument], |(log, _)| log.unit()),
                follows: one.follows[argument].clone(),
                log,
            });
            values.push(Some(value));
        }
        made.push(values);
    }
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        layout.count(),
        Some(kind),
        (None, None),
        |check, position, _| match layout.place(position) {
            Place::Written(at) => {
                let (type_, mark) = types[at];
                let type_ = rebinding.written(check, type_, level, position)?;
                // A constant the loop writes is a binder of its join
                // point, which the rules refuse as written on a path it
                // does not decide (LUS2034).
                let name = written[at];
                let constant =
                    matches!(local_of(check, name), Some((local, _)) if check.is_constant(local));
                Ok::<_, Stop>(BinderPart {
                    name: Some(check.rules.name(name)),
                    mark,
                    constant,
                    type_,
                })
            }
            // Erased, of a type the head solves once the body is walked.
            Place::Opened => Ok(BinderPart {
                name: None,
                mark: Some(luminus_rules::terms::Class::Ghost),
                constant: false,
                type_: check
                    .written_typed(opened_type.ok_or(luminus_rules::Wrong::malformed())?)?,
            }),
            // What is carried is typed over the binders before it.
            Place::Carried(index) => {
                let (type_, mark) = handed_type(check, carried, index, (depth, position))?;
                let mut type_ = rebinding.written(check, type_, level, position)?;
                // A value with parts is its former on each part applied to
                // the written variables and the opened binder.
                if let Some(at) = parted.iter().position(|one| one.index == index) {
                    let binders: Vec<Value> = check.state.scope()[depth..=depth + written.len()]
                        .iter()
                        .map(|entry| Value::from(entry.local))
                        .collect();
                    let value = check.value(&type_)?;
                    let mut arguments = luminus_checker_asking::heads::arguments(check, value)?
                        .ok_or(luminus_rules::Wrong::malformed())?;
                    for (position, (argument, part)) in
                        arguments.iter_mut().zip(&made[at]).enumerate()
                    {
                        if let Some(part) = part {
                            let callee = luminus_rules::Callee::Value(*part);
                            let applied =
                                luminus_checker_asking::unify::applied(check, callee, &binders)?.0;
                            *argument = parted[at].argument_of(check, position, applied)?;
                        }
                    }
                    let with = check
                        .with_arguments(value, &arguments)?
                        .ok_or(luminus_rules::Wrong::malformed())?;
                    type_ = check.written_typed(with)?;
                }
                let name = carried[index].name.map(|name| check.rules.name(name));
                Ok(BinderPart {
                    name,
                    mark,
                    constant: false,
                    type_,
                })
            }
            // An invariant is of the type the entry read, given the
            // binders.
            Place::Invariant(at) => {
                let Some(entry) = entry else {
                    return Err(luminus_rules::Wrong::malformed().into());
                };
                let read = (written.len(), depth);
                let type_ = invariant_type(check, entry.shape, read, (depth + layout.given(), at))?;
                Ok(BinderPart {
                    name: source.name(check, at),
                    mark: source.mark(check, at),
                    constant: false,
                    type_: rebinding.written(check, type_, level, position)?,
                })
            }
            Place::Fuel => {
                let binders: Vec<(Option<&str>, luminus_rules::Local)> = check.state.scope()
                    [depth..]
                    .iter()
                    .map(|entry| (entry.name, entry.local))
                    .collect();
                let (type_, made) =
                    crate::termination::measure::binder(check, node, &binders, written.len())?;
                if let Some(slot) = fuel.as_deref_mut() {
                    *slot = Some(made);
                }
                Ok(BinderPart {
                    name: None,
                    mark: None,
                    constant: false,
                    type_,
                })
            }
        },
        |check, position, _, asked| match layout.place(position) {
            // The value of a cell is found where the access to it is.
            Place::Carried(index) if carried[index].cell => Ok(DefaultPart::Found),
            Place::Written(_) | Place::Opened | Place::Carried(_) => Ok(DefaultPart::Written),
            // The fuel is found, as `= _` is: a call leaves it out
            // (`measure.rs`, `at_call`).
            Place::Fuel => Ok(DefaultPart::Found),
            // An invariant left out is found, as a binder with `= _` is.
            Place::Invariant(at) => Ok(match source.default(check, at, asked)? {
                DefaultPart::Written => DefaultPart::Found,
                other @ (DefaultPart::Found | DefaultPart::Given(_)) => other,
            }),
        },
        |check, position, local| match layout.place(position) {
            Place::Written(at) => {
                let mark = types[at].1;
                check.state.enter_marked(Some(written[at]), local, mark);
            }
            Place::Opened => {
                opened.set(Some(local));
                check
                    .state
                    .enter_own(local, Some(luminus_rules::terms::Class::Ghost));
            }
            Place::Carried(index) => {
                check
                    .state
                    .enter_marked(carried[index].name, local, marks[index]);
            }
            Place::Fuel => check.state.enter_own(local, None),
            Place::Invariant(at) => source.bound(check, at, local),
        },
        |check, _| match meeting {
            // The result is an unknown under the binders, which the
            // meeting solves to what it decides, read over them.
            Some(meeting) => {
                let typed = luminus_checker_tokens::checked::unknown_type(check, at_node(node))?;
                let value = check.value(&typed)?;
                let inner = check
                    .waits_on(value)?
                    .ok_or(luminus_rules::Wrong::malformed())?;
                crate::meetings::meeting::read_under(
                    check,
                    meeting,
                    (inner, rebinding.clone()),
                    (level, layout.given()),
                );
                Ok(typed)
            }
            None => rebinding.written(check, result, level, layout.given()),
        },
    );
    let typed = typed?.0;
    let opened = match (opened.get(), gate) {
        (Some(binder), Some(gate)) => Some((binder, gate)),
        _ => None,
    };
    Ok((typed, opened, parts))
}

/// The invariants of a loop at its entry (`language/values.md`, `loop`,
/// Invariants), found before the body is walked, so that a token the
/// entry gives one is spent there and the loop does not carry it.
///
/// Their telescope is walked once, as the tuple type of the written
/// variables, erased, then the invariants: each invariant's type is read
/// over the written variables as fields, so what it proves of them, as a
/// hole in it, holds for any values (`Entry`). At the entry the tuple is
/// given the current values and each invariant left out is found there as
/// a binder with `= _` is; it is bound in front of the statement and
/// opened into locals with no name. The join point's invariants are the
/// same types given its binders (`signature`). Time: the telescope once,
/// and the call of a tuple.
fn entry_invariants<'s>(
    check: &mut Walking<'s>,
    node: Node,
    written: &[&'s str],
    invariants: &[Item],
    owed: Option<&luminus_checker_asking::token_requests::Held>,
) -> Stopping<Option<Entry>> {
    if invariants.is_empty() {
        return Ok(None);
    }
    let source = SourceBinders::new(check, invariants);
    let rebinding = Rebinding::of(check, written, false, &[])?;
    let level = WriterLevel::now(check);
    let count = written.len() + invariants.len();
    // The tuple's type, and the tuple, are settled before the body: what
    // waits in them is taken up here.
    let ended = crate::statement_end::ends::ended(check, |check| {
        let typed = luminus_checker_asking::function_drivers::tuple_type_driven(
            check,
            count,
            |check, position, _| match written.get(position) {
                Some(name) => {
                    let type_ = type_of(check, name)?;
                    let type_ = rebinding.written(check, type_, level, position)?;
                    let name = Some(check.rules.name(name));
                    Ok(BinderPart {
                        name,
                        mark: Some(luminus_rules::terms::Class::Ghost),
                        constant: false,
                        type_,
                    })
                }
                None => {
                    let at = position - written.len();
                    let part = source.binder(check, at)?;
                    invariant_erased(check, &part, invariants[at])?;
                    Ok(part)
                }
            },
            |check, position, _, asked| match position.checked_sub(written.len()) {
                None => Ok(DefaultPart::Written),
                Some(at) => Ok(match source.default(check, at, asked)? {
                    DefaultPart::Written => DefaultPart::Found,
                    other @ (DefaultPart::Found | DefaultPart::Given(_)) => other,
                }),
            },
            |check, position, local| match written.get(position) {
                Some(name) => {
                    let mark = Some(luminus_rules::terms::Class::Ghost);
                    check.state.enter_marked(Some(*name), local, mark);
                }
                None => source.bound(check, position - written.len(), local),
            },
        );
        let typed = typed?;
        let shape = check.value(&typed)?;
        let expected = check.as_expected(&typed)?;
        let whole = crate::blocks::block::bind_walked_value(check, node, &mut |check| {
            let weak = check.weak_head(expected.type_())?;
            let telescope = check.open(weak)?;
            let signs = check.signature(&telescope)?;
            let left_out: Vec<bool> = (0..count)
                .map(|position| position >= written.len())
                .collect();
            let last = luminus_checker_tokens::given_last(check, &telescope, &left_out, &[])?;
            let step = check.tuple(Fresh::NEW, expected, count)?;
            luminus_checker_tokens::checked::driven(check, last, step, |check, parameter| {
                let position = parameter.position;
                if let Some(name) = written.get(position) {
                    let part = current(check, name)?;
                    return luminus_checker_tokens::checked::checked(
                        check,
                        node,
                        part,
                        parameter.expected,
                    )
                    .map(luminus_checker_tokens::checked::Answer::from);
                }
                // What the thread owes is the token the entry found.
                let at = position - written.len();
                if let (Some(Item::Stated(..)), Some(held)) = (invariants.get(at), owed) {
                    let part = luminus_checker_tokens::moves::written(check, held)?;
                    return luminus_checker_tokens::checked::checked(
                        check,
                        node,
                        part,
                        parameter.expected,
                    )
                    .map(luminus_checker_tokens::checked::Answer::from);
                }
                crate::calls::entries::argument(check, node, None, parameter, &signs[position])
            })
        })?;
        Ok((shape, whole))
    })?;
    let (shape, whole) = ended;

    let opened = crate::blocks::block::opened_statement(check, whole, &vec![None; count])?;
    Ok(Some(Entry {
        shape,
        whole,
        found: opened[written.len()..].to_vec(),
    }))
}

/// What an `unbounded` loop carries of what its thread owes, where code
/// runs (`language/syntax.md`, May not end): `Obligations(thread, .Nil)`,
/// the thread found, asked of the search at the entry with its moves
/// written in front, and the token that answered. None where nothing
/// runs, where the run plays no `Obligations`, and where no token
/// answers: the loop is then written without it, and the rule of a
/// join point that may not end says what is owed (LUS4018). O(one
/// request).
// tidy(forces_wait paths_meet): the entry of a loop is a path of its meeting (`language/values.md`,
// The carried type)
fn owed_at_entry(
    check: &mut Walking<'_>,
    node: Node,
) -> Stopping<Option<(Value, luminus_checker_asking::token_requests::Held)>> {
    use luminus_checker_state::checker::Tried;
    use luminus_names::role_table::Role;
    if check.position_here().nothing_runs()
        || !luminus_checker_asking::library::role_in_scope(check, Role::Obligations)
    {
        return Ok(None);
    }
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let Some(former) = luminus_checker_asking::library::role_value(check, Role::Obligations)?
        else {
            return Ok(Tried::GivenUp(()));
        };
        let Some(declared) = check.type_of_value(former)? else {
            return Ok(Tried::GivenUp(()));
        };
        // `Obligations(thread, owed)`: the thread is found, and the list
        // owed is the empty one at the type of its binder.
        let mut telescope = check.telescope(declared)?;
        let thread_type = check.parameter(&telescope)?;
        let thread_type = check.written_typed(thread_type)?;
        let expected = check.as_expected(&thread_type)?;
        let (_, thread) = luminus_checker_asking::unify::unknown_at(
            check,
            expected,
            at_node(node),
            luminus_checker_state::unknowns::Purpose::Part,
        )?;
        let thread = check.value(&thread)?;
        luminus_checker_asking::unify::give_fitted(check, &mut telescope, thread)?;
        let list = check.parameter(&telescope)?;
        let empty = luminus_rules::enumerations::ListForm::Nil.number();
        let Some(nothing) =
            luminus_checker_asking::unify::constructor_fields(check, list, empty, &[])?
                .and_then(|at| at.value)
        else {
            return Ok(Tried::GivenUp(()));
        };
        let Some(type_) = luminus_checker_asking::library::library_value(
            check,
            Role::Obligations,
            &[thread, nothing],
        )?
        else {
            return Ok(Tried::GivenUp(()));
        };
        Ok(
            match luminus_checker_tokens::answer(
                check,
                (node, luminus_checker_tokens::stages::Boundary::paths_meet()),
                type_,
                (None, &[]),
            )? {
                Some(held) => Tried::Kept((type_, held)),
                None => Tried::GivenUp(()),
            },
        )
    })?;
    Ok(match tried {
        Tried::Kept(found) => Some(found),
        Tried::GivenUp(()) => None,
    })
}

/// What the entry of a loop found of its invariants (`entry_invariants`):
/// the tuple type of the written variables and the invariants, the local
/// of the tuple, and a local for each invariant.
struct Entry {
    shape: Value,
    whole: luminus_rules::Local,
    found: Vec<luminus_rules::Local>,
}

/// The type of the invariant at `at` of a loop, read over the binders
/// before it (`Entry`): the entry's telescope given the written variables
/// at the binders that hold them, from `depth` of the scope, and the
/// invariants before it at theirs, from `invariants`.
fn invariant_type(
    check: &mut Walking<'_>,
    shape: Value,
    (written, depth): (usize, usize),
    (invariants, at): (usize, usize),
) -> Stopping<Value> {
    let weak = check.weak_head(shape)?;
    let mut telescope = check.open(weak)?;
    let given = (0..written).map(|position| depth + position);
    let before = (0..at).map(|position| invariants + position);
    for place in given.chain(before) {
        let local = check.state.scope()[place].local;
        luminus_checker_asking::unify::give_fitted(check, &mut telescope, local.into())?;
    }
    Ok(check.parameter(&telescope)?)
}

/// An invariant runs nothing: a value that runs is a written variable
/// (LUS2022).
// tidy(waits stop_waits): an invariant whose class waits is judged by the rules once it is known,
// as every binder of the loop's function
fn invariant_erased(check: &mut Walking<'_>, part: &BinderPart, item: Item) -> Stopping<()> {
    let type_ = check.value(&part.type_)?;
    // One whose class waits is judged by the rules once it is known, as
    // every binder of the loop's function is.
    match check.held(part.mark, type_, Held::Linear).decided() {
        Ok(Ok(Held::Ghost | Held::Tracked)) | Err(Stop::Waits(_)) => Ok(()),
        Ok(Ok(Held::Free | Held::Linear)) => Err(check.state.error_found_by(
            Code::DefaultDoesNotFit,
            "values.md#loop",
            at_node(item.node()),
            Message::new(
                "an invariant does not run: a value that runs is a local bound before the loop and written in its body",
            ),
        )),
        Ok(Err(refused)) => Err(refused.wrong().into()),
        Err(stop) => Err(stop),
    }
}

/// The current values of the written variables and of what is carried,
/// the first binders of a loop's join point, by their places: a value
/// carried with parts is the token its path recorded where `answered`
/// has one (`luminus_checker_asking`, `heads.rs`).
fn handed_operands<'s>(
    check: &mut Walking<'s>,
    node: Node,
    written: &[&'s str],
    carried: &[Handed<'s>],
    answered: &[luminus_checker_asking::heads::Answered],
    progressed: Option<&crate::termination::servers::Progressed>,
) -> Stopping<Vec<Operand>> {
    let mut operands: Vec<Operand> = Vec::new();
    for name in written {
        let part = current(check, name)?;
        operands.push(Operand::Walked { node, part });
    }
    for (index, &handed) in carried.iter().enumerate() {
        let operand = match answered.iter().find(|answer| answer.carried == index) {
            // The `Effects` of a turn of a server loop is cast as the head
            // casts the token to what the turn did in front of the index
            // at the head of the turn, goes through `progressed`, and is
            // cast on to the binder's.
            Some(answer) if progressed.is_some_and(|turn| turn.carried == index) => {
                let (to_the_turn, past) = answer
                    .casts
                    .split_at(progressed.map_or(0, |turn| turn.casts));
                let token = luminus_rules::Typing::part_apart(check, |check| {
                    let token = luminus_checker_tokens::moves::written(check, &answer.held)?;
                    luminus_checker_tokens::proof_casts::cast_along(check, node, token, to_the_turn)
                })?;
                let part = luminus_rules::Typing::part_apart(check, |check| {
                    let given = match progressed {
                        Some(turn) => crate::termination::servers::given(check, node, turn, token)?,
                        None => token,
                    };
                    luminus_checker_tokens::proof_casts::cast_along(check, node, given, past)
                })?;
                Operand::Walked { node, part }
            }
            Some(answer) => {
                let part = luminus_rules::Typing::part_apart(check, |check| {
                    let token = luminus_checker_tokens::moves::written(check, &answer.held)?;
                    luminus_checker_tokens::proof_casts::cast_along(
                        check,
                        node,
                        token,
                        &answer.casts,
                    )
                })?;
                Operand::Walked { node, part }
            }
            None => carried_operand(check, node, handed)?,
        };
        operands.push(operand);
    }
    Ok(operands)
}

/// The call of a loop where it is written: its written variables and what
/// it carries as they are before it, and its invariants as the entry found
/// them (`entry_invariants`).
// tidy(forces_wait paths_meet): the call of a loop at its entry, once every exit is walked, reads
// the class of the result they fixed
fn call_loop_at_entry<'s>(
    check: &mut Walking<'s>,
    node: Node,
    join: InWork<'s>,
    (written, carried): (&[&'s str], &[Handed<'s>]),
    entry: &[luminus_rules::Local],
) -> Stopping<Typed> {
    let local = join.join;
    // Every exit is walked: the class of the join point's result the rule
    // of the call reads is what they fixed, pressed where paths meet, and
    // LUS2002 where nothing fixes it (`language/syntax.md`, A loop's type).
    let join_type = check.local_type(local);
    let at = luminus_checker_tokens::stages::Boundary::paths_meet();
    luminus_checker_tokens::stages::pressed(check, at, |check| {
        match check.verdict_waits(join_type)? {
            Some(on) => Err(luminus_checker_state::checker::waits(on)),
            None => Ok(()),
        }
    })?;
    // The entry gives a value carried with a log cast to `join(t0, unit)`
    // where that does not convert, as a call casts its own.
    let mut answered = Vec::new();
    if let Some(head) = join.head {
        for (index, steps) in luminus_checker_asking::heads::entry_casts(check, head)? {
            let handed = carried[index];
            if crate::writes::searched(check, handed)? {
                continue;
            }
            let local = standing(check, handed)?;
            let type_ = check.local_type(local);
            let held = luminus_checker_asking::token_requests::Held {
                local,
                path: Vec::new(),
                type_,
            };
            answered.push(luminus_checker_asking::heads::Answered {
                carried: index,
                held,
                casts: steps,
                turned: None,
            });
        }
    }
    let mut operands = handed_operands(check, node, written, carried, &answered, None)?;
    if let Some(head) = join.head {
        operands.insert(written.len(), opened_operand(check, node, head, None));
    }
    for &invariant in entry {
        let part = luminus_rules::Typing::part_apart(check, |check| {
            check.variable(Fresh::NEW, invariant)
        })?;
        operands.push(Operand::Walked { node, part });
    }
    let subject = check.subject();
    let function = check.variable(Fresh::NEW, local)?;
    call_with(check, node, function, subject, operands, None)
}

/// What a loop carries, with the value of each cell it writes before the
/// access to the cell (`language/values.md`, `loop`, Locals of the
/// body): a write to a local with an address writes its access, whose
/// content then differs at each call, so the content is
/// `.Initialized(v)` over an erased binder `v` the loop writes, as a
/// written variable. O(the cells written times what is carried).
fn with_cells<'s>(
    check: &mut Walking<'s>,
    node: Node,
    mut carried: Vec<Handed<'s>>,
) -> Stopping<Vec<Handed<'s>>> {
    for written in written_by(check, node) {
        let name = written.name;
        let Some((at, _)) = local_of(check, name) else {
            continue;
        };
        if crate::places::cells::cell_of(check, at).is_none() {
            continue;
        }
        let mut found = None;
        for (index, &handed) in carried.iter().enumerate() {
            if !handed.token {
                continue;
            }
            let local = standing(check, handed)?;
            let type_ = check.local_type(local);
            if let Some(address) = luminus_checker_tokens::address::access_address(check, type_)?
                && check.converts_where_it_stands(address, Value::Local(at))?
            {
                found = Some(index);
                break;
            }
        }
        if let Some(index) = found {
            let cell = Handed {
                origin: at,
                name: None,
                token: false,
                cell: true,
            };
            carried.insert(index, cell);
        }
    }
    Ok(carried)
}

/// The type and the mark of what a part hands on, its binder or field
/// at `position` of a telescope begun at `depth` of the scope: the
/// value of a cell is of the type the cell holds, erased, and the access
/// after it holds that value.
pub(crate) fn handed_type<'s>(
    check: &mut Walking<'s>,
    carried: &[Handed<'s>],
    index: usize,
    (depth, position): (usize, usize),
) -> Stopping<(Value, Option<luminus_rules::terms::Class>)> {
    let handed = carried[index];
    if handed.cell {
        let held = crate::places::cells::cell_of(check, handed.origin)
            .ok_or(luminus_rules::Wrong::malformed())?
            .held;
        return Ok((held, Some(luminus_rules::terms::Class::Ghost)));
    }
    let local = standing(check, handed)?;
    let mark = check.state.mark_of_local(local);
    let type_ = check.local_type(local);
    let before = index.checked_sub(1).map(|before| carried[before]);
    if let Some(cell) = before.filter(|before| before.cell)
        && let Some(cell_of) = crate::places::cells::cell_of(check, cell.origin)
        && let Some(entry) = position
            .checked_sub(1)
            .and_then(|at| check.state.scope().get(depth + at))
            .map(|entry| Value::from(entry.local))
        && let Some(holding) =
            luminus_checker_tokens::address::access_holding(check, type_, cell_of.held, entry)?
    {
        return Ok((holding, mark));
    }
    Ok((type_, mark))
}

/// Each local that holds a token at a field, opened in front of the loop
/// into names (`in_front::opened_local`), as a pattern takes it apart
/// (`language/tokens.md`, Opening): the pieces of a record are tokens
/// of their own, so the loop carries each field still held as a whole
/// local, and none that a use spent before it, whose name is spent with
/// it (`live_held`). The local is then the constructor of those names.
/// A field that holds a record of tokens in turn is opened by the next
/// pass. Where no statement stands in front, or the local is a cell, has
/// a value or is of a `type` whose constructor this module does not see,
/// it is handed as it stands; and so where the body reads it by name,
/// since the body would read it as the constructor of the names outside
/// and not of the loop's binders (`named`). A written variable is no
/// token the loop carries, and is left whole (`written`). Time: O(the
/// tokens held) for each depth of fields opened, beside the fields
/// written.
fn opened_at_entry(
    check: &mut Walking<'_>,
    named: &[&str],
    written: &[luminus_rules::Local],
) -> Stopping<()> {
    let mut tried: Vec<luminus_rules::Local> = Vec::new();
    loop {
        let mut opened = false;
        for (_, held) in luminus_checker_asking::unify::live_held(check)? {
            let local = held.local;
            if held.path.is_empty() || tried.contains(&local) || written.contains(&local) {
                continue;
            }
            tried.push(local);
            if check.local_value(local).is_some()
                || crate::places::cells::cell_of(check, local).is_some()
                || named
                    .iter()
                    .any(|name| local_of(check, name).is_some_and(|(at, _)| at == local))
            {
                continue;
            }
            let type_ = check.local_type(local);
            let weak = check.weak_head(type_)?;
            if luminus_checker_asking::unify::private_constructor(check, weak)? {
                continue;
            }
            let Some((fields, _)) = luminus_checker_report::printer::field_signs(check, type_)
                .refused_as_none()?
                .flatten()
            else {
                continue;
            };
            opened |= luminus_checker_tokens::in_front::opened_local(check, local, fields.count)?
                .is_some();
        }
        if !opened {
            return Ok(());
        }
    }
}

/// What a loop or a join point carries of the locals around it that its
/// body names and does not write (`handed_locals`): each as a binder and in its
/// result.
pub(crate) fn carried<'s>(
    check: &mut Walking<'s>,
    body: Node,
    written: &[&'s str],
) -> Stopping<Vec<Handed<'s>>> {
    let named = named_in(check, body, written);
    handed_locals(check, named, &[], written, Some(&[]))
}

/// The names of the locals around a part that its body reads and does
/// not write, each once, in the order they are read. O(the names of the
/// body).
fn named_in<'s>(check: &Walking<'s>, body: Node, written: &[&'s str]) -> Vec<&'s str> {
    let statement = check.state.statement();
    let mut named = Vec::new();
    luminus_names::blocks::walk_from(
        statement,
        body,
        &|name| local_of(check, name).is_some() && !written.contains(&name),
        &mut |text, _, _| {
            if !named.contains(&text) {
                named.push(text);
            }
            false
        },
    );
    named
}

/// What a join point, a label or a loop is handed of the locals around
/// it, given the names its body reads but those `bound`, and `also`:
/// each value used once it reads, since its body reads no value used
/// once from before it (`luminus_rules`, `join.rs`), and each local of
/// the scope whose type names one handed, read or not, with a name or
/// with none, but a value used once it does not read, which handing
/// would use. Where `tokens` is given, each token of the scope too, but
/// the locals it names: a loop's written variables, which are binders
/// of its own and enter as its written variables, not as what it
/// carries (`language/values.md`, `loop`, Tokens). Its types are written over the
/// binders before it (`Rebinding`), so a local left outside would keep
/// a type over the local outside, which no longer converts with the
/// binder's: a fact of the scope would not be found for the binder. In
/// the order of the scope, so that a type names only binders before it.
/// O(the names read and the dependents of those handed, by
/// `Dependents`).
pub(crate) fn handed_locals<'s>(
    check: &mut Walking<'s>,
    read: Vec<&'s str>,
    also: &[Handed<'s>],
    bound: &[&'s str],
    tokens: Option<&[luminus_rules::Local]>,
) -> Stopping<Vec<Handed<'s>>> {
    let mut read_locals = Vec::new();
    let mut handed: Vec<(usize, Handed<'s>, luminus_rules::Local)> = Vec::new();
    for &also in also {
        if let Some((position, local)) = check.state.standing_for(also.origin) {
            read_locals.push(local);
            handed.push((position, also, local));
        }
    }
    // Each token of the scope, where asked: the search may take it
    // inside, where no name reads it.
    let live = match tokens {
        Some(_) => luminus_checker_asking::unify::live_tokens(check)?,
        None => Vec::new(),
    };
    let written = tokens.unwrap_or_default();
    for (position, local) in live {
        if handed.iter().any(|&(_, _, at)| at == local) || written.contains(&local) {
            continue;
        }
        let run = &check.below.state;
        let name = run.scope()[position]
            .name
            .filter(|name| run.find_depth(name) == Some(position) && !bound.contains(name));
        let origin = run.origin_of(local);
        read_locals.push(local);
        let (token, cell) = (true, false);
        handed.push((
            position,
            Handed {
                origin,
                name,
                token,
                cell,
            },
            local,
        ));
    }
    for name in read {
        if bound.contains(&name) {
            continue;
        }
        let Some((local, position)) = local_of(check, name) else {
            continue;
        };
        read_locals.push(local);
        if used_once(check, local)? && !handed.iter().any(|&(_, _, at)| at == local) {
            let origin = check.state.origin_of(local);
            let (name, token, cell) = (Some(name), false, false);
            handed.push((
                position,
                Handed {
                    origin,
                    name,
                    token,
                    cell,
                },
                local,
            ));
        }
    }
    // The dependents of each handed, and theirs.
    let mut next = 0;
    while let Some(&(_, _, of)) = handed.get(next) {
        next += 1;
        for (position, dependent) in luminus_checker_state::dependents::dependents_of(
            check,
            of,
            (
                luminus_checker_state::dependents::Through::Type,
                luminus_checker_state::dependents::Named::AsItStands,
            ),
        )? {
            if handed.iter().any(|&(_, _, local)| local == dependent)
                || (!read_locals.contains(&dependent) && used_once(check, dependent)?)
            {
                continue;
            }
            let run = &check.below.state;
            let name = run.scope()[position]
                .name
                .filter(|name| run.find_depth(name) == Some(position));
            if name.is_some_and(|name| bound.contains(&name)) {
                continue;
            }
            let (origin, token, cell) = (run.origin_of(dependent), false, false);
            handed.push((
                position,
                Handed {
                    origin,
                    name,
                    token,
                    cell,
                },
                dependent,
            ));
        }
    }
    handed.sort_by_key(|&(position, _, _)| position);
    Ok(handed.into_iter().map(|(_, handed, _)| handed).collect())
}

/// What a label whose body is the rest of the block of a statement is
/// given of the locals that rest reads, but the names `bound` the
/// statement binds (`handed_locals`). O(the places of the names of the
/// statement), beside the places read once.
pub(crate) fn used_once_in_rest<'s>(
    check: &mut Walking<'s>,
    node: Node,
    bound: &[&'s str],
) -> Stopping<Vec<Handed<'s>>> {
    let run = &mut check.below.state;
    let statement = run.statement();
    let (places, parents) = check
        .statement_walk
        .name_places
        .get_or_insert_with(|| places_of(statement));
    let mut at = node;
    let block = loop {
        match parents[at.index()] {
            Some(parent) if statement.kind(parent) == NodeKind::Block => break Some(parent),
            Some(parent) => at = parent,
            None => break None,
        }
    };
    let Some(block) = block else {
        return Ok(Vec::new());
    };
    let end = |node: Node| crate::writes::end(statement, node);
    let (from, to) = (end(node), end(block));
    let mut read: Vec<&'s str> = places
        .iter()
        .filter(|(_, places)| {
            let first = places.partition_point(|&place| place < from);
            places.get(first).is_some_and(|&place| place < to)
        })
        .map(|(name, _)| *name)
        .collect();
    read.sort_unstable();
    handed_locals(check, read, &[], bound, None)
}

/// Whether the syntax of a part calls a loop in work around it.
pub(crate) fn calls_a_loop(check: &Walking<'_>, node: Node) -> bool {
    let statement = check.state.statement();
    luminus_names::blocks::walk_from(
        statement,
        node,
        &|name| loop_named(check, name).is_some(),
        &mut |_, _, _| true,
    )
}

/// The body of a function or a lambda written in a body, in work: a call
/// of a loop around it would be a jump out of the function, so it is
/// none, and the name of the loop there is LUS5002 where code runs
/// (`misplaced_name`).
pub(crate) struct FunctionBody;

/// Walks the body of a function or a lambda written in a body, which no
/// jump crosses.
pub(crate) fn function_body<'s, T>(
    check: &mut Walking<'s>,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Stopping<T> {
    crate::walk::layer::framed(check, FunctionBody, |check, _| walk(check))?.1
}

/// The body of a function against its result: nothing of the function
/// follows it, so it gives no names it writes, which are the function's
/// binders or its own.
pub(crate) fn body<'s>(check: &mut Walking<'s>, body: Node, result: Expected) -> Stopping<Typed> {
    luminus_structures::setting::with(check, crate::walk::layer::Body(Some(body)), |check| {
        check_against(check, body, result)
    })
}

/// A function written in a body that calls itself, in work: the join
/// point its body is, which `self` and its label name.
pub(crate) struct Recursive<'s> {
    pub(crate) label: Option<&'s str>,
    pub(crate) join: luminus_rules::Local,
    /// The scope where it came in: a local bound since hides its label.
    pub(crate) depth: usize,
}

/// Whether the body of a function written in a body mentions `self` or
/// its label: the function calls itself. O(the nodes of the body).
pub(crate) fn calls_itself(check: &Walking<'_>, label: Option<Name>, body: Option<Node>) -> bool {
    let Some(body) = body else {
        return false;
    };
    let statement = check.state.statement();
    let label = label.map(|label| statement.text(label));
    luminus_names::blocks::walk_from(
        statement,
        body,
        &|name| name == "self" || Some(name) == label,
        &mut |_, _, _| true,
    )
}

/// The join point `self` names, where it names one.
pub(crate) fn self_join(check: &Walking<'_>) -> Option<luminus_rules::Local> {
    check
        .frames
        .last::<Recursive>()
        .map(|recursive| recursive.join)
}

/// The body of a function written in a body that calls itself
/// (`language/values.md`, `loop`, The translation): a join point of the
/// function's type, whose function is the body under the binders, then
/// its call with the function's binders. A call of itself is a call of
/// the join point, which goes down by a list of its binders (LUS5001).
// tidy(decides write_in_front): a function's join point, which hands in no part
pub(crate) fn local_recursion<'s>(
    check: &mut Walking<'s>,
    node: Node,
    label: Option<&'s str>,
    (type_, names, parameters): (Value, &[Option<&'s str>], &[luminus_rules::Local]),
    body: Node,
    result: Expected,
) -> Stopping<Typed> {
    let joined =
        luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
            let statement = writing.statement.clone();
            luminus_checker_tokens::in_front::write_in_front(check, statement, (), |check, ()| {
                recursive_join(check, writing, node, label, (type_, names), body)
            })
        });
    let luminus_checker_tokens::in_front::InFront::Written(joined) = joined else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let join = joined?;
    let subject = check.subject();
    let function = check.variable(Fresh::NEW, join)?;
    let mut operands = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let local = *parameter;
        let part =
            luminus_rules::Typing::part_apart(check, |check| check.variable(Fresh::NEW, local))?;
        operands.push(Operand::Walked { node, part });
    }
    let called = call_with(check, node, function, subject, operands, None)?;
    luminus_checker_tokens::checked::checked(check, node, called, result)
}

// tidy(drops_error): the stop of the order passes up once the join point is ended, which it is on
// every path
fn recursive_join<'s>(
    check: &mut Walking<'s>,
    writing: &mut luminus_checker_tokens::in_front::Writing<'s>,
    node: Node,
    label: Option<&'s str>,
    (type_, names): (Value, &[Option<&'s str>]),
    body: Node,
) -> Stopping<luminus_rules::Local> {
    writing.reserve(check, 1);
    let interned = label.map(|label| check.rules.name(label));
    // The join point has a fuel after the function's binders, whose
    // measure is found once its body is walked (`measure.rs`).
    let fueled = crate::termination::measure::available(check);
    let mut made = None;
    let declaring = check.join_begins(Fresh::NEW, interned);
    let written = match fueled {
        false => check.written_typed(type_)?,
        true => {
            let (typed, fuel, _) =
                crate::termination::measure::fueled_type(check, node, type_, names)?;
            made = Some(fuel);
            typed
        }
    };
    let (binding, awaited) = declaring.answer(check, &mut writing.sequence, written)?;
    let join = binding.name();
    check.state.enter(None, binding.name());
    let depth = check.state.scope().len();
    // The fuel outlives the frame: `measure::ends` reads it after the
    // body.
    let fuel_at = names.len();
    let fuel = made.map(|made| crate::termination::measure::begins(check, join, fuel_at, made));
    let expected = binding.expected();
    let recursive = Recursive { label, join, depth };
    let (_, function) = crate::walk::layer::framed(check, recursive, |check, _| {
        luminus_checker_asking::function_drivers::function_driven(
            check,
            (expected, Some(awaited)),
            None,
            fuel_at + usize::from(fueled),
            |check, position| {
                names
                    .get(position)
                    .copied()
                    .flatten()
                    .map(|name| check.rules.name(name))
            },
            |check, position, local, mark| match names.get(position) {
                Some(name) => check.state.enter(*name, local),
                None => {
                    crate::termination::measure::binder_entered(check, local);
                    check.state.enter_own(local, mark);
                }
            },
            |check, _, asked| {
                luminus_checker_tokens::in_front::body(check, (asked, None), |check| {
                    self::body(check, body, asked)
                })
            },
        )
    })?;
    let function = match function {
        Ok(function) => function,
        Err(stop) => {
            if let Some(fuel) = fuel {
                crate::termination::measure::given_up(check, fuel)?;
            }
            return Err(stop);
        }
    };
    let calls = check.join_calls()?;
    let place = check.state.place(at_node(node));
    let order = match fuel {
        // A function in a body is no loop: none of its calls waits.
        Some(fuel) => {
            let what = crate::termination::measure::Recursion::Function;
            crate::termination::measure::ends(check, fuel, &calls, place, what).map(|(order, _)| order)
        }
        None => luminus_checker_state::termination::join_order(&calls, place).ok_or_else(|| {
            check.state.error(
                Code::RecursionNotStructural,
                at_node(node),
                Message::new(
                    "this function calls itself, and no list of its binders goes down at every call: write a `fuel`, or a `loop`",
                ),
            )
        }),
    };
    // The join point ends on every path; a stop of the order passes up
    // once it has.
    #[expect(
        clippy::disallowed_methods,
        reason = "the order's stop passes up below, once the join point is ended"
    )]
    let read = order.as_deref().map_or(&[][..], |order| order);
    let ends = join_ended(check, &mut writing.sequence, binding, function, Some(read));
    order?;
    ends?;
    Ok(join)
}
