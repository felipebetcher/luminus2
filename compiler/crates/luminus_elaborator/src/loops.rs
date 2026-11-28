//! A `loop`, a function in a body that calls itself, and the jumps to
//! them (`language/values.md`, `loop`).
//!
//! **A loop** is a join point (`luminus_kernel`, `join.rs`) bound in front
//! of its statement and called where it is written. Its binders are its
//! written variables, what it carries, and its invariants: it carries the
//! values used once around it that its body names and each local whose
//! type names one of those, a hypothesis among them, each found by the
//! local it stands for and not by its name (`Handed`), and the tokens the
//! search could take inside; its result is the tuple of the written
//! variables, its value and what it carries, which the statement in front
//! opens. The entry is a path of the loop: its invariants are found in
//! front of the statement before the body is walked, so a token one takes
//! is spent there and not carried, and the binder of each stands for what
//! the entry found (`entry_invariants`). A token a use on the path spent is asked of the search at a call
//! and at an end. A local with an address the loop writes is no written
//! variable: the value of its cell is one, erased, and the access to the
//! cell holds it (`with_cells`). A loop at an end of another part gives
//! that part's result only where it jumps to a loop around it; any other
//! is a value there, with a result of its own (`paths.rs`, `hands_on`).
//!
//! A join point, a loop and a label are handed the values used once that
//! their body reads and every local whose type names one handed, with a
//! name or with none, each found by the local it stands for (`Handed`,
//! `Elaboration::standing_for`), the dependents by an index of the scope
//! (`Dependents`). A loop's exits meet as the ends of a `match` do
//! (`meetings.rs`): its result is decided once its body is walked, the
//! result of its join point an unknown under its binders that the meeting
//! solves. A loop none of whose binders takes a value used once carries no
//! token and is decided before its body. Where a value it carries has a
//! type that is a former called on arguments, those arguments are parts
//! its head decides once the body is walked (`heads.rs`): each is an
//! unknown made outside the join point (`part_unknowns`), the join point
//! has one more erased binder, after its written variables, with a field
//! for each part (`opened_tuple`), and a call is a path that waits on the
//! head (`jumped`, `turned`).
//!
//! **A call that comes back.** Where nothing runs, a call of a loop that
//! is no jump is the call of its join point at the current values,
//! opened in front of its statement as the loop's result is
//! (`comes_back`): the written variables are bound to what that run left,
//! and its value is the call's. So a loop there hands out every written
//! variable, and its fuel goes down at the call as at a jump. Nothing
//! runs in an erased position or in a tracked function (`Check::kind_here`,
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

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{
    BinderPart, DefaultPart, Descent, Expected, Fresh, Held, Standing, Typed, Value,
};
use luminus_syntax::{Children, Expression, Node, NodeKind, Postfix, Token};

use crate::elaboration::{Elab, Elaborator, Stop, node as at_node};
use crate::expression::{Operand, call_with, check_against, stand_at, unknown_type};
use crate::front;
use crate::labels::label;
use crate::signatures::{Item, SourceBinders};
use crate::writes::{
    Ends, Rebinding, WriterLevel, carried_operand, current, end_ends, ends_at, exit, hand_on,
    handed_out, local_of, mark_of, opened, places_of, read_after, type_of, under_binders,
    written_by, written_locals,
};
use luminus_structures::Map;

/// A loop in work.
pub(crate) struct InWork<'s> {
    pub(crate) name: &'s str,
    /// The `loop` itself.
    pub(crate) node: Node,
    /// Its join point.
    join: Value,
    /// The scope where its name came in: a local bound since hides it.
    pub(crate) depth: usize,
    /// The part whose result it gives, by the place of its frame (`context.rs`).
    ends: usize,
    pub(crate) written: Vec<&'s str>,
    pub(crate) carried: Vec<Handed<'s>>,
    /// Its head, where something it carries has parts
    /// (`Elaboration::heads`).
    head: Option<usize>,
}

impl InWork<'_> {
    /// The scope where its name came in.
    pub(crate) fn depth(&self) -> usize {
        self.depth
    }

    /// The part whose result it gives, by the place of its frame (`context.rs`).
    pub(crate) fn ends(&self) -> usize {
        self.ends
    }
}

/// The signals a loop waits on, where a call of it leaves them out
/// (`language/values.md`, How it ends, 3): the latest value of the role
/// `Waits` its body bound, which is the binder itself or a wait spent on
/// it (`threads.wait`). The kernel reads which (`luminus_kernel`,
/// `termination.rs`, `Descent::Waits`). A call of an outer loop from an
/// inner one reads only what the outer body bound around the inner loop.
/// None for any other binder, and for a call from outside the loop.
/// O(the scope of the loop).
pub(crate) fn waits_at_call(
    check: &mut Elaborator<'_>,
    function: Value,
    parameter: &luminus_kernel::Parameter,
    node: Node,
) -> Option<Elab<Typed>> {
    let loops: Vec<(Value, usize)> = check
        .elaboration
        .context
        .iter::<InWork>()
        .map(|(_, in_work)| (in_work.join, in_work.depth))
        .collect();
    let at = loops.iter().position(|&(join, _)| join == function)?;
    match crate::roles::type_plays(check, parameter.expected.type_(), crate::roles::Role::Waits) {
        Ok(true) => {}
        Ok(false) => return None,
        Err(stop) => return Some(Err(stop)),
    }
    let from = loops[at].1;
    let innermost = at + 1 == loops.len();
    let to = loops
        .get(at + 1)
        .map_or(check.elaboration.scope.len(), |&(_, depth)| depth);
    Some(waits_of(check, from, to).and_then(|found| {
        let (latest, binder) = found.ok_or(luminus_kernel::Wrong::Malformed)?;
        if innermost && latest != binder {
            check.elaboration.logs.waited.push((function, node));
        }
        let typed = check.variable(Fresh::NEW, latest)?;
        crate::expression::checked(check, node, typed, parameter.expected)
    }))
}

/// The innermost and the outermost local of the scope between `from` and
/// `to` whose type plays the role `Waits`: a wait spent last, and the
/// binder of the loop.
fn waits_of(
    check: &mut Elaborator<'_>,
    from: usize,
    to: usize,
) -> Elab<Option<(luminus_kernel::Local, luminus_kernel::Local)>> {
    let mut found = None;
    for at in from..to {
        let Value::Local(local) = check.elaboration.scope[at].local else {
            continue;
        };
        let type_ = check.local_type(local);
        if crate::roles::type_plays(check, type_, crate::roles::Role::Waits)? {
            found = Some(match found {
                None => (local, local),
                Some((_, binder)) => (local, binder),
            });
        }
    }
    Ok(found)
}

/// The position of the binder a loop's turns wait on, read off what
/// each call passes (`luminus_kernel`, `Passed::Waited`), and the calls
/// that do not wait.
fn waiting(
    calls: &[Box<[luminus_kernel::Passed]>],
) -> (Option<u32>, Vec<Box<[luminus_kernel::Passed]>>) {
    let waits = calls
        .iter()
        .flat_map(|passed| passed.iter())
        .find_map(|passed| match passed {
            luminus_kernel::Passed::Waited(position) => Some(*position),
            _ => None,
        });
    let rest = calls
        .iter()
        .filter(|passed| {
            !waits.is_some_and(|waits| {
                matches!(
                    passed.get(waits as usize),
                    Some(luminus_kernel::Passed::Waited(_))
                )
            })
        })
        .cloned()
        .collect();
    (waits, rest)
}

/// Whether a local is an access to the cell of a local with an address.
pub(crate) fn of_a_cell(check: &mut Elaborator<'_>, local: luminus_kernel::Local) -> Elab<bool> {
    let type_ = check.local_type(local);
    Ok(match crate::tokens::access_address(check, type_)? {
        Some(address) => matches!(check.force(address)?,
            Value::Local(at) if crate::cells::cell_of(check, at).is_some()),
        None => false,
    })
}

/// Whether a local of the scope holds a value used once.
pub(crate) fn used_once(check: &mut Elaborator<'_>, local: luminus_kernel::Local) -> bool {
    let mark = check.elaboration.mark_of_local(local);
    let type_ = check.local_type(local);
    matches!(
        check.held(mark, type_, Held::Linear),
        Ok(Held::Linear | Held::Tracked)
    )
}

/// The local that stands for one handed on where the walk is.
pub(crate) fn standing(check: &Elaborator<'_>, handed: Handed<'_>) -> Elab<luminus_kernel::Local> {
    standing_for(check, handed.origin)
}

/// The local that stands for an origin where the walk is.
pub(crate) fn standing_for(
    check: &Elaborator<'_>,
    origin: luminus_kernel::Local,
) -> Elab<luminus_kernel::Local> {
    match check.elaboration.standing_for(origin) {
        Some((_, local)) => Ok(local),
        None => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// The value of a local handed on where the walk stands, typed apart,
/// for a rule that places it.
pub(crate) fn current_standing<'s>(
    check: &mut Elaborator<'s>,
    origin: luminus_kernel::Local,
) -> Elab<Typed> {
    let local = standing_for(check, origin)?;
    Ok(check.walked_apart(|check| check.variable(Fresh::NEW, local))?)
}

/// The node a node of the statement in work stands in; none for its
/// root. O(1), beside the parents of the statement, read once.
pub(crate) fn parent_of(check: &mut Elaborator<'_>, node: Node) -> Option<Node> {
    let run = &mut check.elaboration;
    let statement = run.statement;
    let (_, parents) = run
        .of_statement
        .name_places
        .get_or_insert_with(|| places_of(statement));
    parents[node.index()]
}

/// What a jump is: a call of a loop in work, `name(...)`, or its
/// `name.break(...)`.
#[derive(Clone, Copy)]
pub(crate) struct Jump<'s> {
    /// Which loop in work, by the place of its frame (`context.rs`).
    pub(crate) of: usize,
    pub(crate) breaks: bool,
    entries: Children<'s>,
    /// The expression of the jump, where a call that does not fit is
    /// blamed.
    call: Node,
}

/// Whether an expression is a jump.
pub(crate) fn is_jump(check: &Elaborator<'_>, node: Node) -> bool {
    jump(check, node).is_some()
}

/// The jump an expression is, where it is one: a call of a loop in work
/// whose body holds the expression outside every function written in
/// it, which a call of the loop would leave (`FunctionBody`).
pub(crate) fn jump<'s>(check: &Elaborator<'s>, node: Node) -> Option<Jump<'s>> {
    let statement = check.elaboration.statement;
    let Expression::Operand { primary, postfixes } = statement.expression(node) else {
        return None;
    };
    let Expression::Name(name) = statement.expression(primary) else {
        return None;
    };
    let of = reached(check, statement.token_text(name))?;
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
fn reached(check: &Elaborator<'_>, name: &str) -> Option<usize> {
    let of = loop_named(check, name)?;
    let crossed = check
        .elaboration
        .context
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
    check: &mut Elaborator<'s>,
    node: Node,
    name: &str,
    postfixes: &[Postfix<'s>],
) -> Elab<Option<Typed>> {
    let nothing_runs = check.kind_here() != luminus_terms::Kind::Runs;
    let ([Postfix::Call(entries)], true) = (postfixes, nothing_runs) else {
        return Ok(None);
    };
    let Some(of) = reached(check, name) else {
        return Ok(None);
    };
    let subject = check.subject();
    let (written, meeting) = {
        let context = &check.elaboration.context;
        let ends = context.get::<Ends>(context.get::<InWork>(of).ends);
        (ends.written.clone(), ends.meeting)
    };
    // The call gives the loop's result where it stands: the head and the
    // meeting of the exits are decided here, each over what was walked.
    let head = check.elaboration.context.get::<InWork>(of).head;
    if let Some(head) = head {
        crate::heads::decided_where_read(check, head)?;
    }
    if let Some(meeting) = meeting {
        crate::meetings::decided_where_read(check, node, meeting)?;
    }
    let call = match head {
        Some(head) => {
            let path = crate::heads::path(check, head)?;
            call_on_path(check, node, (head, path, Some(*entries)))?
        }
        None => call_loop(check, node, of, Some(*entries))?,
    };
    if !meeting.is_none_or(|meeting| crate::meetings::gives_tuple(check, meeting)) {
        return Ok(Some(call));
    }
    let after = match meeting {
        Some(meeting) => crate::meetings::opened_fields(check, meeting),
        None => Vec::new(),
    };
    opened(check, node, &subject, call, &written, &after).map(Some)
}

/// The loop in work a name names, where no local bound since hides it.
pub(crate) fn loop_named(check: &Elaborator<'_>, name: &str) -> Option<usize> {
    let run = &check.elaboration;
    let (of, _) = run
        .context
        .iter::<InWork>()
        .find(|(_, in_work)| in_work.name == name)?;
    match run.find_depth(name) {
        Some(depth) if depth >= run.context.get::<InWork>(of).depth => None,
        _ => Some(of),
    }
}

/// The error of the name of a loop in an expression that is no jump at
/// an end: a call of it, or its `break`, comes back nowhere in code that
/// runs (LUS5002); the name is no value, and `break` is its only field
/// (LUS2011).
pub(crate) fn misplaced_name<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    postfixes: &[Postfix<'s>],
) -> Stop {
    match postfixes {
        [Postfix::Call(_), ..] | [Postfix::Break, Postfix::Call(_), ..] => not_a_jump(check, node),
        _ => check.elaboration.error_found_by(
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
pub(crate) fn not_a_jump(check: &mut Elaborator<'_>, node: Node) -> Stop {
    let message = match check.kind_here() == luminus_terms::Kind::Runs {
        false => Message::new(
            "`name.break(...)` is a jump: it stands as the last expression, or the last statement, of a block that ends a path of the loop's body",
        ),
        true => Message::new(
            "a call of a loop and `name.break(...)` are jumps: each stands as the last expression, or the last statement, of a block that ends a path of the loop's body",
        ),
    };
    check.elaboration.error_found_by(
        Code::LoopCallNotInTailPosition,
        "values.md#loop",
        at_node(node),
        message,
    )
}

/// What `name.break(...)` leaves its loop with: the one value, or none.
pub(crate) fn break_value(
    check: &mut Elaborator<'_>,
    node: Node,
    jump: Jump<'_>,
) -> Elab<Option<Node>> {
    let statement = check.elaboration.statement;
    let entries: Vec<Node> = jump.entries.collect();
    match entries[..] {
        [] => Ok(None),
        [entry] => Ok(Some(statement.entry(entry).value)),
        _ => Err(check.elaboration.error(
            Code::WrongNumberOfArguments,
            at_node(node),
            Message::new("`break` leaves a loop with one value, or with none"),
        )),
    }
}

/// A jump at an end of a part in work: a call of the loop, at its
/// binders, or the tuple its exit gives, with the value of a `break`
/// named where the path left (`paths.rs`).
pub(crate) fn jumped<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    jump: Jump<'s>,
    ends: usize,
    value: Option<luminus_kernel::Local>,
    expected: Expected,
) -> Elab<Typed> {
    let gives = check.elaboration.context.get::<InWork>(jump.of).ends;
    // An end of a label's entry is an end of the part at whose end the
    // label's sequence stands.
    let mut at = ends;
    while at != gives {
        let Some((_, outer)) = check.elaboration.context.get::<Ends>(at).label else {
            return Err(not_a_jump(check, node));
        };
        at = outer;
    }
    if jump.breaks {
        return match check.elaboration.context.get::<Ends>(gives).meeting {
            Some(meeting) => {
                crate::meetings::broken(check, node, (gives, meeting), value, expected)
            }
            None => exit(check, node, gives, value, expected),
        };
    }
    // A call of a loop stands where it is written.
    let node = jump.call;
    // A call of a loop whose head is not decided is a path of the head,
    // and waits for it (`heads.rs`).
    if let Some(head) = check.elaboration.context.get::<InWork>(jump.of).head
        && crate::heads::waits(check, head)
        && let Some(on) = crate::heads::waited_on(check, head)
    {
        let path = crate::heads::path(check, head)?;
        let step = crate::walk::Step::Turn {
            node,
            head,
            path,
            entries: jump.entries,
            expected,
        };
        let placeholder = crate::walk::postpone(check, step, Some(expected), on, at_node(node))?;
        let value = check.value(&placeholder)?;
        if let Some(at) = check.waits_on(value)? {
            crate::heads::stands(check, head, path, at);
        }
        return Ok(placeholder);
    }
    // A head a call that comes back decided already gives this call its
    // path at once.
    if let Some(head) = check.elaboration.context.get::<InWork>(jump.of).head {
        let path = crate::heads::path(check, head)?;
        return turned(check, node, (head, path, Some(jump.entries)), expected);
    }
    let typed = call_loop(check, node, jump.of, Some(jump.entries))?;
    crate::expression::checked(check, node, typed, expected)
}

/// A call of a loop: its written variables and what it carries at their
/// current values, and its invariants as `entries` writes them, by name,
/// and found where they are left out.
fn call_loop<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    of: usize,
    entries: Option<Children<'s>>,
) -> Elab<Typed> {
    let (join, written, carried) = {
        let in_work = &check.elaboration.context.get::<InWork>(of);
        (
            in_work.join,
            in_work.written.clone(),
            in_work.carried.clone(),
        )
    };
    let Value::Local(join) = join else {
        return Err(luminus_kernel::Wrong::Malformed.into());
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
    check: &mut Elaborator<'s>,
    node: Node,
    (join, written, carried): (luminus_kernel::Local, &[&'s str], &[Handed<'s>]),
    (opened, answered): (Option<Operand>, Vec<(usize, crate::tokens::Held)>),
    entries: Option<Children<'s>>,
) -> Elab<Typed> {
    let statement = check.elaboration.statement;
    let mut operands = handed_operands(check, node, written, carried, &answered)?;
    if let Some(opened) = opened {
        operands.insert(written.len(), opened);
    }
    for entry in entries.into_iter().flatten() {
        let entry = statement.entry(entry);
        if entry.name.is_none() {
            return Err(check.elaboration.error(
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
    let written = entries.map(|entries| (entries, crate::call::Callee::Counted));
    call_with(check, node, function, subject, operands, written)
}

/// The operand of the opened parts of a loop's head on a path: the tuple
/// of their values there, at the entry where `path` is none; left out
/// where a value is missing, so that the call says what is wrong.
fn opened_operand(check: &Elaborator<'_>, node: Node, head: usize, path: Option<usize>) -> Operand {
    let values: Option<Vec<Value>> = crate::heads::opened_values(check, head, path)
        .into_iter()
        .collect();
    match values {
        Some(values) => Operand::Values { node, values },
        None => Operand::LeftOut(node),
    }
}

/// A call of a loop taken up once its head is decided (`walk.rs`,
/// `Step::Turn`): the call of its join point with the opened parts of
/// its path.
pub(crate) fn turned<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (head, path, entries): (usize, usize, Option<Children<'s>>),
    expected: Expected,
) -> Elab<Typed> {
    let typed = call_on_path(check, node, (head, path, entries))?;
    crate::expression::checked(check, node, typed, expected)
}

/// The call of a loop's join point on a path of its decided head: the
/// opened parts and the tokens that answered there.
fn call_on_path<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (head, path, entries): (usize, usize, Option<Children<'s>>),
) -> Elab<Typed> {
    let (join, written, carried) = {
        let at = &check.elaboration.heads[head];
        (at.join, at.written.clone(), at.carried.clone())
    };
    let opened = opened_operand(check, node, head, Some(path));
    let answered = crate::heads::answers(check, head, path);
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
    check: &mut Elaborator<'s>,
    node: Node,
    (name, invariants, unbounded, body): (Token, Option<Children<'s>>, bool, Node),
    expected: Option<Expected>,
) -> Elab<Typed> {
    let subject = check.subject();
    let statement = check.elaboration.statement;
    let text = statement.token_text(name);
    // The written variables are the locals around it the body writes.
    let written = written_locals(check, node)?;
    // The entry is a path of the loop's head: its invariants are found
    // before the body, and a token one takes is spent there, so the loop
    // does not carry it.
    let invariants: Vec<Item> = invariants.into_iter().flatten().map(Item::Binder).collect();
    let entry = entry_invariants(check, node, &written, &invariants)?;
    // An invariant's name hides the local of that name around the loop.
    let mut bound = written.clone();
    let statement = check.elaboration.statement;
    for item in &invariants {
        if let luminus_syntax::BinderForm::Binder { name, .. } = statement.binder(item.node()) {
            bound.push(statement.token_text(name));
        }
    }
    let mut carried = carried(check, body, &bound)?;
    if let Some(entry) = &entry {
        carried
            .retain(|handed| handed.origin != entry.whole && !entry.found.contains(&handed.origin));
    }
    let carried = with_cells(check, node, carried)?;
    // What the loop hands out is what is read after it. Where nothing
    // runs a call of it may come back, after which every written
    // variable is read (`comes_back`).
    let handed_written = match check.standing() {
        Standing::Erased => written.clone(),
        _ => read_after(check, node, &written),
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
    let (ends, own) = match inherited {
        Some(ends) => (ends, None),
        None => {
            let value = match expected {
                Some(expected) => expected,
                None => {
                    let typed = unknown_type(check, at_node(node))?;
                    check.as_expected(&typed)?
                }
            };
            let (meeting, result) =
                crate::meetings::begin(check, node, (handed.0.clone(), named.clone()), value)?;
            let depth = check.elaboration.scope.len();
            let ends = check.elaboration.context.push(Ends {
                result,
                written: handed.0.clone(),
                carried: named.clone(),
                value: value.type_(),
                label: None,
                depth,
                meeting: Some(meeting),
                tails: Vec::new(),
            });
            (ends, Some((value, meeting)))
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
            Some((_, meeting)) => crate::meetings::decide(check, node, meeting)?,
            None => false,
        };
        let found = entry.as_ref().map_or(&[][..], |entry| &entry.found[..]);
        let call = call_loop_at_entry(check, node, join, (&written, &carried), found)?;
        Ok((call, tuple))
    });
    if own.is_some() {
        end_ends(check);
    }
    let (call, tuple) = walked?;
    let Some((value, meeting)) = own else {
        // The call is the end itself.
        return match expected {
            Some(expected) => crate::expression::checked(check, node, call, expected),
            None => Ok(call),
        };
    };
    if !tuple {
        return crate::expression::checked(check, node, call, value);
    }
    let after = crate::meetings::opened_fields(check, meeting);
    let opened = opened(check, node, &subject, call, &handed.0, &after)?;
    // The value comes out at the type its field states, which fits the
    // one expected, waiting where an unknown does.
    crate::expression::checked(check, node, opened, value)
}

/// The join point of a loop, bound in front of the statement in work.
/// The answer is the loop in work, popped, with its join point.
fn join_point<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (name, ends): (&'s str, usize),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    invariants: (&[Item], Option<&Entry>),
    unbounded: bool,
    body: Node,
) -> Elab<InWork<'s>> {
    let Some(mut writing) = front::take(check) else {
        return Err(check.elaboration.error_found_by(
            Code::CallIsNoTerm,
            "theory.md#rules",
            at_node(node),
            Message::new("a loop runs, and nothing runs here"),
        ));
    };
    let statement = writing.statement;
    let outcome = crate::front::write_in_front(check, statement, (), |check, ()| {
        join_in(
            check,
            &mut writing,
            node,
            (name, ends),
            (written, carried),
            invariants,
            unbounded,
            body,
        )
    });
    front::put(check, writing);
    outcome
}

#[expect(clippy::too_many_arguments, reason = "the parts of a loop")]
fn join_in<'s>(
    check: &mut Elaborator<'s>,
    writing: &mut crate::statements::Writing<'s>,
    node: Node,
    (name, ends): (&'s str, usize),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (invariants, entry): (&[Item], Option<&Entry>),
    unbounded: bool,
    body: Node,
) -> Elab<InWork<'s>> {
    // A loop that may end has a fuel, last, whose measure is found once
    // its body is walked (`measure.rs`).
    let fueled = !unbounded && crate::measure::available(check);
    let result = check.elaboration.context.get::<Ends>(ends).result;
    // Where its exits meet and what crosses is not decided yet, its result
    // is decided with the meeting, and read under its binders.
    let meeting = check
        .elaboration
        .context
        .get::<Ends>(ends)
        .meeting
        .filter(|&meeting| !crate::meetings::is_decided(check, meeting));
    writing.reserve(check, 1);
    let interned = check.writer_mut().name(name);
    // A join point is code of the function around it, and of its kind
    // where it stands.
    let kind = check.kind_here();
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
    if let Some(meeting) = check.elaboration.context.get::<Ends>(ends).meeting {
        let join = binding.expected().type_();
        crate::meetings::decided_unless_carried(check, node, meeting, join)?;
    }
    // Where what it carries has parts, its head decides them once the
    // body is walked (`heads.rs`).
    let head = match (opened, binding.name()) {
        (Some(opened), Value::Local(join)) => {
            let made = (join, written.to_vec(), carried.to_vec());
            let head = crate::heads::Head::new(node, made, Some(opened), head_parts);
            check.elaboration.heads.push(head);
            Some(check.elaboration.heads.len() - 1)
        }
        _ => None,
    };
    // The join point is a name of the sequence with no name of the
    // source: the loop's name is in scope in its body alone.
    check.elaboration.enter(None, binding.name());
    let in_work = InWork {
        name,
        node,
        join: binding.name(),
        depth: check.elaboration.scope.len(),
        ends,
        written: written.to_vec(),
        carried: carried.to_vec(),
        head,
    };
    // The fuel outlives the frame: `measure::ends` reads it after the
    // body.
    if let (Some(made), Value::Local(join)) = (made, binding.name()) {
        crate::measure::begins(check, join, layout.fuel_at(), made);
    }
    check.elaboration.context.push(in_work);
    let inside = check.elaboration.scope.len();
    let level = WriterLevel::now(check);
    let source = SourceBinders::new(check, invariants);
    let expected = binding.expected();
    let rebinding = Rebinding::of(check, written, layout.opened, carried)?;
    let function = crate::functions::function_driven(
        check,
        (expected, Some(awaited)),
        Some(kind),
        layout.count(),
        |check, position| match layout.place(position) {
            Place::Written(at) => Some(check.writer_mut().name(written[at])),
            Place::Carried(at) => carried[at].name.map(|name| check.writer_mut().name(name)),
            Place::Opened | Place::Fuel => None,
            Place::Invariant(at) => source.name(check, at),
        },
        |check, position, local, mark| match layout.place(position) {
            Place::Written(at) => check
                .elaboration
                .enter_marked(Some(written[at]), local, mark),
            Place::Carried(at) if !carried[at].cell => {
                let origin = carried[at].origin;
                check
                    .elaboration
                    .enter_standing_for(carried[at].name, local, mark, origin);
            }
            Place::Carried(at) => check
                .elaboration
                .enter_marked(carried[at].name, local, mark),
            Place::Opened => check.elaboration.enter_marked(None, local, mark),
            Place::Fuel => {
                crate::measure::binder_entered(check, local);
                check.elaboration.enter_marked(None, local, mark);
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
                let binders: Vec<Value> = check.elaboration.scope[inside..=inside + layout.written]
                    .iter()
                    .map(|entry| entry.local)
                    .collect();
                let reads = (rebinding.clone(), level, layout.given());
                crate::heads::enters(check, head, reads, &binders);
            }
            under_binders(check, (&rebinding, level), |check| {
                front::body(check, (asked, Some(ends)), |check| {
                    let walked = self::body(check, body, asked)?;
                    if let Some(head) = head {
                        crate::heads::decide(check, head)?;
                    }
                    Ok(walked)
                })
            })
        },
    );
    let in_work = check.elaboration.context.pop::<InWork>();
    let function = match function {
        Ok(function) => function,
        Err(stop) => {
            if fueled {
                check.elaboration.context.pop::<crate::measure::Fuel>();
            }
            return Err(stop);
        }
    };
    let calls = check.join_calls()?;
    let (waits, calls) = waiting(&calls);
    let place = check.elaboration.place(at_node(node));
    let order = match (unbounded, fueled) {
        (true, _) => Ok(None),
        (false, true) => crate::measure::ends(check, &calls, place, crate::measure::Recursion::Loop).map(Some),
        (false, false) => match crate::termination::join_order(&calls, place) {
            Some(order) => Ok(Some(order)),
            None => Err(check.elaboration.error_found_by(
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
            join_ended(
                check,
                &mut writing.sequence,
                binding,
                function,
                Descent::Unbounded,
            )?;
            return Err(stop);
        }
    };
    // What the statement says of how the loop ends stands at the loop.
    stand_at(check, at_node(node));
    let descent = match (&order, waits) {
        (None, _) => Descent::Unbounded,
        (Some(order), None) => Descent::Order(order),
        (Some(order), Some(waits)) => Descent::Waits { waits, order },
    };
    join_ended(check, &mut writing.sequence, binding, function, descent)?;
    Ok(in_work)
}

/// The end of the rule of a statement that binds a join point, driven:
/// its function compared with its type, then the statement ended
/// (`luminus_kernel`, `join.rs`). The answer is the name.
pub(crate) fn join_ended(
    check: &mut Elaborator<'_>,
    sequence: &mut luminus_kernel::Sequence,
    binding: luminus_kernel::JoinBinding,
    function: Typed,
    descent: Descent<'_>,
) -> Elab<Value> {
    let walked = binding.function(check, function)?;
    let walked = crate::unify::next(check, walked)?;
    Ok(walked.ends(check, sequence, descent)?)
}

/// The places of a loop's binders (`language/values.md`, `loop`, The
/// translation): its written variables, the binder of its opened parts
/// where something it carries has parts (`heads.rs`), what it carries, its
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
/// (`heads.rs`): its place among what is carried, the arguments of its
/// type at the entry, their types, the written variables whose value at
/// the entry each is, and which are parts. An argument by which the
/// search chooses a token, its address and its part, and one that is a
/// type, says which token it is, as its former does: it is no part, and
/// stays as the entry wrote it, over the binders, so one the entry wrote
/// over written variables follows them.
struct Parted<'s> {
    index: usize,
    arguments: Vec<Value>,
    types: Vec<Value>,
    follows: Vec<crate::heads::Follows<'s>>,
    parts: Vec<bool>,
}

/// The values a loop carries whose types have parts (`Parted`): each token
/// in a loop that runs whose type at the entry is a former, a constructor
/// or a declared member called on arguments. The value of a
/// cell, and the access that holds it, have none: the value is a written
/// variable of its own (`with_cells`).
fn parted<'s>(
    check: &mut Elaborator<'s>,
    kind: luminus_terms::Kind,
    written: &[&'s str],
    carried: &[Handed<'s>],
) -> Elab<Vec<Parted<'s>>> {
    if kind == luminus_terms::Kind::Erased {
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
        let Some(arguments) = crate::meetings::arguments(check, type_)? else {
            continue;
        };
        let types = crate::meetings::argument_types(check, type_, &arguments)?;
        let choosing = crate::tokens::choosing(check, type_)?;
        let mut follows = Vec::with_capacity(arguments.len());
        let mut parts = Vec::with_capacity(arguments.len());
        for (position, (&argument, &of)) in arguments.iter().zip(&types).enumerate() {
            follows.push(followed(check, written, argument, of)?);
            let sort = matches!(check.weak_head(of)?, Value::Sort(..));
            parts.push(!sort && !choosing.contains(&position));
        }
        if parts.iter().any(|&part| part) {
            parted.push(Parted {
                index,
                arguments,
                types,
                follows,
                parts,
            });
        }
    }
    Ok(parted)
}

/// The written variables whose value where the walk stands is `value`,
/// of the type `of`, in the order of their bindings: one of that type, or
/// one whose number through the view of its type it is.
fn followed<'s>(
    check: &mut Elaborator<'s>,
    written: &[&'s str],
    value: Value,
    of: Value,
) -> Elab<crate::heads::Follows<'s>> {
    let mut follows = Vec::new();
    for &name in written {
        let Some((local, _)) = local_of(check, name) else {
            continue;
        };
        let type_ = type_of(check, name)?;
        if check.converts_with_parts_open(type_, of)? {
            if check.converts_with_parts_open(local, value)? {
                follows.push((name, local, None));
            }
            continue;
        }
        let Some(view) = crate::views::view_of(check, type_)? else {
            continue;
        };
        if !check.converts_with_parts_open(view.system, of)? {
            continue;
        }
        let callee = luminus_kernel::Callee::Field(view.view, 0);
        let number = crate::unify::applied(check, callee, &[local])?.0;
        if check.converts_with_parts_open(number, value)? {
            follows.push((name, local, Some(view)));
        }
    }
    Ok(follows)
}

/// The tuple type of the parts of what a loop carries, each erased, at
/// its type at the entry: the type of its opened binder (`heads.rs`).
fn opened_tuple(check: &mut Elaborator<'_>, types: &[Value]) -> Elab<Value> {
    let typed = crate::signatures::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            Ok(BinderPart {
                name: None,
                mark: Some(luminus_terms::Class::Ghost),
                constant: false,
                type_: check.written_typed(types[position])?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.elaboration.enter(None, local),
    );
    Ok(check.value(&typed?)?)
}

/// The unknowns of the parts of a value a loop carries (`heads.rs`), made
/// in the scope around the loop, before its binders: each a function of
/// the written variables and the opened binder, of the type of its place
/// in the former, so the signature reads it applied to its binders and
/// the body to its own, a Miller pattern either way. A join point's
/// function is typed under its own name, a level past its type: an
/// unknown made among the binders of the type would be read in the body
/// at shifted levels, which nothing can solve another unknown to. The
/// answer is, for each argument, the unknown and its value.
fn part_unknowns(
    check: &mut Elaborator<'_>,
    node: Node,
    written: &[&str],
    (type_, opened): (Value, Value),
    parted: &Parted<'_>,
) -> Elab<Vec<Option<(luminus_terms::Unknown, Value)>>> {
    let forced = check.force(type_)?;
    let Some(declared) = check.head_type(forced)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let rebinding = Rebinding::of(check, written, false, &[])?;
    let mut made: Vec<Option<(luminus_terms::Unknown, Value)>> =
        Vec::with_capacity(parted.parts.len());
    for &part in &parted.parts {
        if !part {
            made.push(None);
            continue;
        }
        let depth = check.elaboration.scope.len();
        let level = WriterLevel::now(check);
        let typed = crate::signatures::function_type_driven(
            check,
            written.len() + 1,
            Some(luminus_terms::Kind::Erased),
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
                    mark: Some(luminus_terms::Class::Ghost),
                    constant: false,
                    type_,
                })
            },
            |_, _, _, _| Ok(DefaultPart::Written),
            |check, _, local| check.elaboration.enter(None, local),
            // The type of its place, given the arguments before it as they
            // read over these binders: a part applied to them, any other
            // as the entry wrote it.
            |check, _| {
                let binders: Vec<Value> = check.elaboration.scope[depth..]
                    .iter()
                    .map(|entry| entry.local)
                    .collect();
                let mut telescope = check.telescope(declared)?;
                for (at, before) in made.iter().enumerate() {
                    let argument = match before {
                        Some((_, part)) => {
                            let callee = luminus_kernel::Callee::Value(*part);
                            crate::unify::applied(check, callee, &binders)?.0
                        }
                        None => {
                            let entry = parted.arguments[at];
                            let typed = rebinding.written(check, entry, level, written.len())?;
                            check.value(&typed)?
                        }
                    };
                    crate::unify::give_fitted(check, &mut telescope, argument)?;
                }
                let type_ = check.parameter(&telescope)?;
                Ok(check.written_typed(type_)?)
            },
        );
        let expected = check.as_expected(&typed?.0)?;
        let (unknown, hole) = crate::expression::unknown_at(
            check,
            expected,
            at_node(node),
            crate::unknowns::Purpose::Made,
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
    check: &mut Elaborator<'s>,
    (kind, node): (luminus_terms::Kind, Node),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (invariants, entry): (&[Item], Option<&Entry>),
    (result, meeting): (Value, Option<usize>),
    mut fuel: Option<&mut Option<crate::measure::Made>>,
) -> Elab<(
    Typed,
    Option<(luminus_kernel::Local, luminus_terms::Unknown)>,
    Vec<crate::heads::Part<'s>>,
)> {
    let parted = parted(check, kind, written, carried)?;
    let layout = Layout {
        written: written.len(),
        opened: !parted.is_empty(),
        carried: carried.len(),
        invariants: invariants.len(),
        fueled: fuel.is_some(),
    };
    let mut types: Vec<(Value, Option<luminus_terms::Class>)> = Vec::with_capacity(written.len());
    for name in written {
        types.push((type_of(check, name)?, mark_of(check, name)));
    }
    let rebinding = Rebinding::of(check, written, layout.opened, carried)?;
    let depth = check.elaboration.scope.len();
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
                    let parts = one.parts.iter();
                    one.types
                        .iter()
                        .zip(parts)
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
    let mut parts: Vec<crate::heads::Part<'s>> = Vec::new();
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
            parts.push(crate::heads::Part {
                carried: one.index,
                argument: argument as u32,
                unknown,
                type_: one.types[argument],
                entry: one.arguments[argument],
                follows: one.follows[argument].clone(),
            });
            values.push(Some(value));
        }
        made.push(values);
    }
    let typed = crate::signatures::function_type_driven(
        check,
        layout.count(),
        Some(kind),
        (None, None),
        |check, position, _| match layout.place(position) {
            Place::Written(at) => {
                let (type_, mark) = types[at];
                let type_ = rebinding.written(check, type_, level, position)?;
                // A constant the loop writes is a binder of its join
                // point, which the kernel refuses as written on a path it
                // does not decide (LUS2034).
                let name = written[at];
                let constant = matches!(local_of(check, name),
                    Some((Value::Local(local), _)) if check.is_constant(local));
                Ok::<_, Stop>(BinderPart {
                    name: Some(check.writer_mut().name(name)),
                    mark,
                    constant,
                    type_,
                })
            }
            // Erased, of a type the head solves once the body is walked.
            Place::Opened => Ok(BinderPart {
                name: None,
                mark: Some(luminus_terms::Class::Ghost),
                constant: false,
                type_: check.written_typed(opened_type.ok_or(luminus_kernel::Wrong::Malformed)?)?,
            }),
            // What is carried is typed over the binders before it.
            Place::Carried(index) => {
                let (type_, mark) = handed_type(check, carried, index, (depth, position))?;
                let mut type_ = rebinding.written(check, type_, level, position)?;
                // A value with parts is its former on each part applied to
                // the written variables and the opened binder.
                if let Some(at) = parted.iter().position(|one| one.index == index) {
                    let binders: Vec<Value> = check.elaboration.scope
                        [depth..=depth + written.len()]
                        .iter()
                        .map(|entry| entry.local)
                        .collect();
                    let value = check.value(&type_)?;
                    let mut arguments = crate::meetings::arguments(check, value)?
                        .ok_or(luminus_kernel::Wrong::Malformed)?;
                    for (argument, part) in arguments.iter_mut().zip(&made[at]) {
                        if let Some(part) = part {
                            let callee = luminus_kernel::Callee::Value(*part);
                            *argument = crate::unify::applied(check, callee, &binders)?.0;
                        }
                    }
                    let with = check
                        .with_arguments(value, &arguments)?
                        .ok_or(luminus_kernel::Wrong::Malformed)?;
                    type_ = check.written_typed(with)?;
                }
                let name = carried[index]
                    .name
                    .map(|name| check.writer_mut().name(name));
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
                    return Err(luminus_kernel::Wrong::Malformed.into());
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
                let binders: Vec<(Option<&str>, Value)> = check.elaboration.scope[depth..]
                    .iter()
                    .map(|entry| (entry.name, entry.local))
                    .collect();
                let (type_, made) = crate::measure::binder(check, node, &binders, written.len())?;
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
                other => other,
            }),
        },
        |check, position, local| match layout.place(position) {
            Place::Written(at) => {
                let mark = types[at].1;
                check
                    .elaboration
                    .enter_marked(Some(written[at]), local, mark);
            }
            Place::Opened => {
                if let Value::Local(local) = local {
                    opened.set(Some(local));
                }
                check
                    .elaboration
                    .enter_marked(None, local, Some(luminus_terms::Class::Ghost));
            }
            Place::Carried(index) => {
                check
                    .elaboration
                    .enter_marked(carried[index].name, local, marks[index]);
            }
            Place::Fuel => check.elaboration.enter_marked(None, local, None),
            Place::Invariant(at) => source.bound(check, at, local),
        },
        |check, _| match meeting {
            // The result is an unknown under the binders, which the
            // meeting solves to what it decides, read over them.
            Some(meeting) => {
                let typed = crate::expression::unknown_type(check, at_node(node))?;
                let value = check.value(&typed)?;
                let inner = check
                    .waits_on(value)?
                    .ok_or(luminus_kernel::Wrong::Malformed)?;
                crate::meetings::read_under(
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
    check: &mut Elaborator<'s>,
    node: Node,
    written: &[&'s str],
    invariants: &[Item],
) -> Elab<Option<Entry>> {
    if invariants.is_empty() {
        return Ok(None);
    }
    let source = SourceBinders::new(check, invariants);
    let rebinding = Rebinding::of(check, written, false, &[])?;
    let level = WriterLevel::now(check);
    let count = written.len() + invariants.len();
    // The tuple's type, and the tuple, are settled before the body: what
    // waits in them is taken up here.
    let since = crate::unify::Since::begin(check);
    let typed = crate::signatures::tuple_type_driven(
        check,
        count,
        |check, position, _| match written.get(position) {
            Some(name) => {
                let type_ = type_of(check, name)?;
                let type_ = rebinding.written(check, type_, level, position)?;
                let name = Some(check.writer_mut().name(name));
                Ok(BinderPart {
                    name,
                    mark: Some(luminus_terms::Class::Ghost),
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
                other => other,
            }),
        },
        |check, position, local| match written.get(position) {
            Some(name) => {
                let mark = Some(luminus_terms::Class::Ghost);
                check.elaboration.enter_marked(Some(*name), local, mark);
            }
            None => source.bound(check, position - written.len(), local),
        },
    );
    let typed = typed?;
    let shape = check.value(&typed)?;
    let expected = check.as_expected(&typed)?;
    let whole = crate::statements::bind_walked_value(check, node, &mut |check| {
        let weak = check.weak_head(expected.type_())?;
        let telescope = check.open(weak)?;
        let signs = check.signature(&telescope)?;
        let left_out: Vec<bool> = (0..count)
            .map(|position| position >= written.len())
            .collect();
        let last = crate::tokens::given_last(check, &telescope, &left_out)?;
        let step = check.tuple(Fresh::NEW, expected, count)?;
        crate::call::driven(check, last, step, |check, parameter| {
            let position = parameter.position;
            if let Some(name) = written.get(position) {
                let part = current(check, name)?;
                return crate::expression::checked(check, node, part, parameter.expected)
                    .map(crate::call::Answer::from);
            }
            crate::call::argument(check, node, None, parameter, &signs[position])
        })
    })?;
    crate::unify::settle_statement(check, since)?;
    let Value::Local(whole) = whole else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let opened = crate::statements::opened_statement(check, whole, &vec![None; count])?;
    Ok(Some(Entry {
        shape,
        whole,
        found: opened[written.len()..].to_vec(),
    }))
}

/// What the entry of a loop found of its invariants (`entry_invariants`):
/// the tuple type of the written variables and the invariants, the local
/// of the tuple, and a local for each invariant.
struct Entry {
    shape: Value,
    whole: luminus_kernel::Local,
    found: Vec<luminus_kernel::Local>,
}

/// The type of the invariant at `at` of a loop, read over the binders
/// before it (`Entry`): the entry's telescope given the written variables
/// at the binders that hold them, from `depth` of the scope, and the
/// invariants before it at theirs, from `invariants`.
fn invariant_type(
    check: &mut Elaborator<'_>,
    shape: Value,
    (written, depth): (usize, usize),
    (invariants, at): (usize, usize),
) -> Elab<Value> {
    let weak = check.weak_head(shape)?;
    let mut telescope = check.open(weak)?;
    let given = (0..written).map(|position| depth + position);
    let before = (0..at).map(|position| invariants + position);
    for place in given.chain(before) {
        let local = check.elaboration.scope[place].local;
        crate::unify::give_fitted(check, &mut telescope, local)?;
    }
    Ok(check.parameter(&telescope)?)
}

/// An invariant runs nothing: a value that runs is a written variable
/// (LUS2022).
fn invariant_erased(check: &mut Elaborator<'_>, part: &BinderPart, item: Item) -> Elab<()> {
    let type_ = check.value(&part.type_)?;
    match check.held(part.mark, type_, Held::Linear) {
        Ok(Held::Ghost | Held::Tracked) => Ok(()),
        Ok(Held::Free | Held::Linear) => Err(check.elaboration.error_found_by(
            Code::DefaultDoesNotFit,
            "values.md#loop",
            at_node(item.node()),
            Message::new(
                "an invariant does not run: a value that runs is a local bound before the loop and written in its body",
            ),
        )),
        Err(luminus_kernel::Refusal::Stuck(_)) => Ok(()),
        Err(luminus_kernel::Refusal::Wrong(wrong) | luminus_kernel::Refusal::Differs(wrong, _)) => Err(wrong.into()),
    }
}

/// The current values of the written variables and of what is carried,
/// the first binders of a loop's join point, by their places: a value
/// carried with parts is the token its path recorded where `answered`
/// has one (`heads.rs`).
fn handed_operands<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    written: &[&'s str],
    carried: &[Handed<'s>],
    answered: &[(usize, crate::tokens::Held)],
) -> Elab<Vec<Operand>> {
    let mut operands: Vec<Operand> = Vec::new();
    for name in written {
        let part = current(check, name)?;
        operands.push(Operand::Walked { node, part });
    }
    for (index, &handed) in carried.iter().enumerate() {
        let operand = match answered.iter().find(|(at, _)| *at == index) {
            Some((_, held)) => {
                let part = check.walked_apart(|check| crate::tokens::written(check, held))?;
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
fn call_loop_at_entry<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    join: InWork<'s>,
    (written, carried): (&[&'s str], &[Handed<'s>]),
    entry: &[luminus_kernel::Local],
) -> Elab<Typed> {
    let Value::Local(local) = join.join else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let mut operands = handed_operands(check, node, written, carried, &[])?;
    if let Some(head) = join.head {
        operands.insert(written.len(), opened_operand(check, node, head, None));
    }
    for &invariant in entry {
        let part = check.walked_apart(|check| check.variable(Fresh::NEW, invariant))?;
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
    check: &mut Elaborator<'s>,
    node: Node,
    mut carried: Vec<Handed<'s>>,
) -> Elab<Vec<Handed<'s>>> {
    for written in written_by(check, node) {
        let name = written.name;
        let Some((Value::Local(at), _)) = local_of(check, name) else {
            continue;
        };
        if crate::cells::cell_of(check, at).is_none() {
            continue;
        }
        let mut found = None;
        for (index, &handed) in carried.iter().enumerate() {
            if !handed.token {
                continue;
            }
            let local = standing(check, handed)?;
            let type_ = check.local_type(local);
            if let Some(address) = crate::tokens::access_address(check, type_)?
                && check.converts_as_it_stands(address, Value::Local(at))?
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
    check: &mut Elaborator<'s>,
    carried: &[Handed<'s>],
    index: usize,
    (depth, position): (usize, usize),
) -> Elab<(Value, Option<luminus_terms::Class>)> {
    let handed = carried[index];
    if handed.cell {
        let held = crate::cells::cell_of(check, handed.origin)
            .ok_or(luminus_kernel::Wrong::Malformed)?
            .held;
        return Ok((held, Some(luminus_terms::Class::Ghost)));
    }
    let local = standing(check, handed)?;
    let mark = check.elaboration.mark_of_local(local);
    let type_ = check.local_type(local);
    let before = index.checked_sub(1).map(|before| carried[before]);
    if let Some(cell) = before.filter(|before| before.cell)
        && let Some(cell_of) = crate::cells::cell_of(check, cell.origin)
        && let Some(entry) = position
            .checked_sub(1)
            .and_then(|at| check.elaboration.scope.get(depth + at))
        && let Some(holding) =
            crate::tokens::access_holding(check, type_, cell_of.held, entry.local)?
    {
        return Ok((holding, mark));
    }
    Ok((type_, mark))
}

/// What a loop or a join point carries of the locals around it that its
/// body names and does not write (`handed_locals`): each as a binder and in its
/// result.
pub(crate) fn carried<'s>(
    check: &mut Elaborator<'s>,
    body: Node,
    written: &[&'s str],
) -> Elab<Vec<Handed<'s>>> {
    let statement = check.elaboration.statement;
    let mut named = Vec::new();
    crate::blocks::walk_from(
        statement,
        body,
        &|name| local_of(check, name).is_some() && !written.contains(&name),
        &mut |name, _| {
            let text = statement.token_text(name);
            if !named.contains(&text) {
                named.push(text);
            }
            false
        },
    );
    handed_locals(check, named, &[], written, true)
}

/// A local a part in work hands on, as a binder of its join point or
/// its label and as a field of its result: the local it stands for,
/// which finds what stands for it where the walk is
/// (`Elaboration::standing_for`), and the name the source reads it by, where one
/// does. A local with no name, or whose name a later binder hides, is
/// handed as any other.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Handed<'s> {
    pub(crate) origin: luminus_kernel::Local,
    pub(crate) name: Option<&'s str>,
    /// A token the search may take inside, read by a name or not, which
    /// a call and an end ask of the search.
    pub(crate) token: bool,
    /// The value of the cell at the address `origin`, which a loop
    /// writes: an erased binder with no name, which the access to the
    /// cell, handed on after it, holds (`with_cells`).
    pub(crate) cell: bool,
}

/// What a join point, a label or a loop is handed of the locals around
/// it, given the names its body reads but those `bound`, and `also`:
/// each value used once it reads, since its body reads no value used
/// once from before it (`luminus_kernel`, `join.rs`), and each local of
/// the scope whose type names one handed, read or not, with a name or
/// with none, but a value used once it does not read, which handing
/// would use. Its types are written over the
/// binders before it (`Rebinding`), so a local left outside would keep
/// a type over the local outside, which no longer converts with the
/// binder's: a fact of the scope would not be found for the binder. In
/// the order of the scope, so that a type names only binders before it.
/// O(the names read and the dependents of those handed, by
/// `Dependents`).
pub(crate) fn handed_locals<'s>(
    check: &mut Elaborator<'s>,
    read: Vec<&'s str>,
    also: &[Handed<'s>],
    bound: &[&'s str],
    tokens: bool,
) -> Elab<Vec<Handed<'s>>> {
    let mut read_locals = Vec::new();
    let mut handed: Vec<(usize, Handed<'s>, luminus_kernel::Local)> = Vec::new();
    for &also in also {
        if let Some((position, local)) = check.elaboration.standing_for(also.origin) {
            read_locals.push(local);
            handed.push((position, also, local));
        }
    }
    // Each token of the scope, where asked: the search may take it
    // inside, where no name reads it.
    let live = if tokens {
        crate::unify::live_tokens(check)?
    } else {
        Vec::new()
    };
    for (position, local) in live {
        if handed.iter().any(|&(_, _, at)| at == local) {
            continue;
        }
        let run = &check.elaboration;
        let name = run.scope[position]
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
        let Some((Value::Local(local), position)) = local_of(check, name) else {
            continue;
        };
        read_locals.push(local);
        if used_once(check, local) && !handed.iter().any(|&(_, _, at)| at == local) {
            let origin = check.elaboration.origin_of(local);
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
        for (position, dependent) in dependents_of(check, of)? {
            if handed.iter().any(|&(_, _, local)| local == dependent)
                || (!read_locals.contains(&dependent) && used_once(check, dependent))
            {
                continue;
            }
            let run = &check.elaboration;
            let name = run.scope[position]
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

/// The locals of the scope by the locals their types name, so that what
/// a part in work is handed costs the dependents of what it hands and not
/// the scope (`handed_locals`). Entered when first asked for, each binder
/// of the scope once, as `Hypotheses` is (`unify.rs`): `indexed` is the
/// binders entered, a prefix of the scope as long as each stands where it
/// stood, and a dependent whose binder left the scope is dropped where
/// it is met.
///
/// Time: O(the types of the binders that entered the scope since the
/// last question) to enter, then O(the dependents of one local) for a
/// question. Space: one entry for each local a type of the scope names.
#[derive(Default)]
pub(crate) struct Dependents {
    indexed: Vec<u32>,
    of: Map<luminus_kernel::Local, Vec<Dependent>>,
}

/// A local whose type names another: its binder and its place in the
/// scope.
#[derive(Clone, Copy)]
struct Dependent {
    position: u32,
    binder: u32,
    local: luminus_kernel::Local,
}

/// The locals in scope whose types name `local`, each with its place in
/// the scope (`Dependents`).
fn dependents_of(
    check: &mut Elaborator<'_>,
    local: luminus_kernel::Local,
) -> Elab<Vec<(usize, luminus_kernel::Local)>> {
    let run = &mut check.elaboration;
    let kept = run.indexed_standing(&run.dependents.indexed, |&binder| binder);
    run.dependents.indexed.truncate(kept);
    for position in kept..check.elaboration.scope.len() {
        let entry = &check.elaboration.scope[position];
        let (value, binder) = (entry.local, entry.binder);
        check.elaboration.dependents.indexed.push(binder);
        let Value::Local(dependent) = value else {
            continue;
        };
        let type_ = check.local_type(dependent);
        for named in check.locals_named(type_)? {
            let found = Dependent {
                position: position as u32,
                binder,
                local: dependent,
            };
            check
                .elaboration
                .dependents
                .of
                .entry(named)
                .or_default()
                .push(found);
        }
    }
    let run = &mut check.elaboration;
    let indexed = &run.dependents.indexed;
    let Some(found) = run.dependents.of.get_mut(&local) else {
        return Ok(Vec::new());
    };
    found.retain(|found| indexed.get(found.position as usize) == Some(&found.binder));
    Ok(found
        .iter()
        .map(|found| (found.position as usize, found.local))
        .collect())
}

/// What a label whose body is the rest of the block of a statement is
/// given of the locals that rest reads, but the names `bound` the
/// statement binds (`handed_locals`). O(the places of the names of the
/// statement), beside the places read once.
pub(crate) fn used_once_in_rest<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    bound: &[&'s str],
) -> Elab<Vec<Handed<'s>>> {
    let run = &mut check.elaboration;
    let statement = run.statement;
    let (places, parents) = run
        .of_statement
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
    let end =
        |node: Node| (statement.first_token(node).index() + statement.token_count(node)) as u32;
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
    handed_locals(check, read, &[], bound, false)
}

/// Whether the syntax of a part calls a loop in work around it.
pub(crate) fn calls_a_loop(check: &Elaborator<'_>, node: Node) -> bool {
    let statement = check.elaboration.statement;
    crate::blocks::walk_from(
        statement,
        node,
        &|name| loop_named(check, name).is_some(),
        &mut |_, _| true,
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
    check: &mut Elaborator<'s>,
    walk: impl FnOnce(&mut Elaborator<'s>) -> T,
) -> T {
    check.elaboration.context.push(FunctionBody);
    let walked = walk(check);
    check.elaboration.context.pop::<FunctionBody>();
    walked
}

/// The body of a function against its result: nothing of the function
/// follows it, so it gives no names it writes, which are the function's
/// binders or its own.
pub(crate) fn body<'s>(check: &mut Elaborator<'s>, body: Node, result: Expected) -> Elab<Typed> {
    let outer = check.elaboration.of_statement.body.replace(body);
    let walked = check_against(check, body, result);
    check.elaboration.of_statement.body = outer;
    walked
}

/// A function written in a body that calls itself, in work: the join
/// point its body is, which `self` and its label name.
pub(crate) struct Recursive<'s> {
    pub(crate) label: Option<&'s str>,
    pub(crate) join: luminus_kernel::Local,
    /// The scope where it came in: a local bound since hides its label.
    pub(crate) depth: usize,
}

/// Whether the body of a function written in a body mentions `self` or
/// its label: the function calls itself. O(the nodes of the body).
pub(crate) fn calls_itself(
    check: &Elaborator<'_>,
    label: Option<Token>,
    body: Option<Node>,
) -> bool {
    let Some(body) = body else {
        return false;
    };
    let statement = check.elaboration.statement;
    let label = label.map(|label| statement.token_text(label));
    crate::blocks::walk_from(
        statement,
        body,
        &|name| name == "self" || Some(name) == label,
        &mut |_, _| true,
    )
}

/// The join point `self` names, where it names one.
pub(crate) fn self_join(check: &Elaborator<'_>) -> Option<luminus_kernel::Local> {
    check
        .elaboration
        .context
        .last::<Recursive>()
        .map(|recursive| recursive.join)
}

/// The body of a function written in a body that calls itself
/// (`language/values.md`, `loop`, The translation): a join point of the
/// function's type, whose function is the body under the binders, then
/// its call with the function's binders. A call of itself is a call of
/// the join point, which goes down by a list of its binders (LUS5001).
pub(crate) fn local_recursion<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    label: Option<&'s str>,
    (type_, names, parameters): (Value, &[Option<&'s str>], &[Value]),
    body: Node,
    result: Expected,
) -> Elab<Typed> {
    let Some(mut writing) = front::take(check) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let statement = writing.statement;
    let joined = crate::front::write_in_front(check, statement, (), |check, ()| {
        recursive_join(check, &mut writing, node, label, (type_, names), body)
    });
    front::put(check, writing);
    let join = joined?;
    let subject = check.subject();
    let function = check.variable(Fresh::NEW, join)?;
    let mut operands = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let Value::Local(local) = *parameter else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let part = check.walked_apart(|check| check.variable(Fresh::NEW, local))?;
        operands.push(Operand::Walked { node, part });
    }
    let called = call_with(check, node, function, subject, operands, None)?;
    crate::expression::checked(check, node, called, result)
}

fn recursive_join<'s>(
    check: &mut Elaborator<'s>,
    writing: &mut crate::statements::Writing<'s>,
    node: Node,
    label: Option<&'s str>,
    (type_, names): (Value, &[Option<&'s str>]),
    body: Node,
) -> Elab<luminus_kernel::Local> {
    writing.reserve(check, 1);
    let interned = label.map(|label| check.writer_mut().name(label));
    // The join point has a fuel after the function's binders, whose
    // measure is found once its body is walked (`measure.rs`).
    let fueled = crate::measure::available(check);
    let mut made = None;
    let declaring = check.join_begins(Fresh::NEW, interned);
    let written = match fueled {
        false => check.written_typed(type_)?,
        true => {
            let (typed, fuel, _) = crate::measure::fueled_type(check, node, type_, names)?;
            made = Some(fuel);
            typed
        }
    };
    let (binding, awaited) = declaring.answer(check, &mut writing.sequence, written)?;
    let Value::Local(join) = binding.name() else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    check.elaboration.enter(None, binding.name());
    let depth = check.elaboration.scope.len();
    // The fuel outlives the frame: `measure::ends` reads it after the
    // body.
    let fuel_at = names.len();
    if let Some(made) = made {
        crate::measure::begins(check, join, fuel_at, made);
    }
    check
        .elaboration
        .context
        .push(Recursive { label, join, depth });
    let expected = binding.expected();
    let function = crate::functions::function_driven(
        check,
        (expected, Some(awaited)),
        None,
        fuel_at + usize::from(fueled),
        |check, position| {
            names
                .get(position)
                .copied()
                .flatten()
                .map(|name| check.writer_mut().name(name))
        },
        |check, position, local, mark| match names.get(position) {
            Some(name) => check.elaboration.enter(*name, local),
            None => {
                crate::measure::binder_entered(check, local);
                check.elaboration.enter_marked(None, local, mark);
            }
        },
        |check, _, asked| front::body(check, (asked, None), |check| self::body(check, body, asked)),
    );
    check.elaboration.context.pop::<Recursive>();
    let function = match function {
        Ok(function) => function,
        Err(stop) => {
            if fueled {
                check.elaboration.context.pop::<crate::measure::Fuel>();
            }
            return Err(stop);
        }
    };
    let calls = check.join_calls()?;
    let place = check.elaboration.place(at_node(node));
    let order = match fueled {
        true => crate::measure::ends(check, &calls, place, crate::measure::Recursion::Function),
        false => crate::termination::join_order(&calls, place).ok_or_else(|| {
            check.elaboration.error(
                Code::RecursionNotStructural,
                at_node(node),
                Message::new(
                    "this function calls itself, and no list of its binders goes down at every call: write a `fuel`, or a `loop`",
                ),
            )
        }),
    };
    let ends = join_ended(
        check,
        &mut writing.sequence,
        binding,
        function,
        Descent::Order(order.as_deref().map_or(&[][..], |order| order)),
    );
    let _ = order?;
    ends?;
    Ok(join)
}
