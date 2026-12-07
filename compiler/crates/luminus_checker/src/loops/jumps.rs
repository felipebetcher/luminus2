//! A jump: a call of a loop in work, `name(...)`, or its
//! `name.break(...)`, at an end of a part in work (`jumped`); a call of a
//! loop that is no jump, where nothing runs (`comes_back`); and the
//! errors of a jump out of place (LUS5002).
//!
//! **A call that comes back.** Where nothing runs, a call of a loop that
//! is no jump is the call of its join point at the current values,
//! opened in front of its statement as the loop's result is
//! (`comes_back`): the written variables are bound to what that run left,
//! and its value is the call's. So a loop there hands out every written
//! variable, and its fuel goes down at the call as at a jump.
//!
//! Time: O(the parts in work between the jump and its loop), and O(the
//! loop's binders) at each call.

use crate::loops::calls::{call_join, call_loop, call_on_path, turned};
use crate::loops::in_work::{InWork, loop_named};
use crate::loops::local_recursion::FunctionBody;
use crate::walk::root::Walking;
use crate::writes::{Ends, exit, opened};
use luminus_abstract_syntax::{Children, Node, Postfix};
use luminus_checker_state::checker::CheckAsked;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::heads::Handed;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::{Expected, Typed};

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
    let statement = check.checker.here.statement();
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
    let nothing_runs = check
        .checker
        .rules
        .count_kept()
        .position_here()
        .nothing_runs();
    let ([only], true) = (postfixes, nothing_runs) else {
        return Ok(None);
    };
    let Some(entries) = only.call() else {
        return Ok(None);
    };
    let Some(of) = reached(check, name) else {
        return Ok(None);
    };
    let subject = check.checker.rules.counting().subject();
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
        crate::meetings::decided_early::decided_where_read(check, node, meeting)?;
    }
    let call = match head {
        Some(head) => {
            let path = crate::loops::loop_heads::path(check, node, head)?;
            call_on_path(check, node, (head, path, Some(entries)))?
        }
        None => call_loop(check, node, of, Some(entries))?,
    };
    if !meeting.is_none_or(|meeting| crate::meetings::decision::gives_tuple(check, meeting)) {
        return Ok(Some(call));
    }
    let after = match meeting {
        Some(meeting) => crate::meetings::decision::opened_fields(check, meeting),
        None => Vec::new(),
    };
    opened(check, node, &subject, call, &written, &after).map(Some)
}

/// The error of the name of a loop in an expression that is no jump at
/// an end: a call of it, or its `break`, comes back nowhere in code that
/// runs (LUS5002); the name is no value, and `break` is its only field
/// (LUS2011).
pub(crate) fn misplaced_name<'s>(
    check: &mut luminus_checker_state::checker::Checker<'s>,
    node: Node,
    postfixes: &[Postfix<'s>],
) -> Stop {
    match postfixes {
        [Postfix::Call(_), ..] | [Postfix::Break, Postfix::Call(_), ..] => not_a_jump(check.checker(), node),
        _ => check.error_found_by(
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
pub(crate) fn not_a_jump(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    node: Node,
) -> Stop {
    let message = match !check.rules.count_kept().position_here().nothing_runs() {
        false => Message::new(
            "`name.break(...)` is a jump: it stands as the last expression, or the last statement, of a block that ends a path of the loop's body",
        ),
        true => Message::new(
            "a call of a loop and `name.break(...)` are jumps: each stands as the last expression, or the last statement, of a block that ends a path of the loop's body",
        ),
    };
    check.error_found_by(
        Code::LoopCallNotInTailPosition,
        "values.md#loop",
        at_node(node),
        message,
    )
}

/// What `name.break(...)` leaves its loop with: the one value, or none.
pub(crate) fn break_value(
    check: &mut Checker<'_>,
    node: Node,
    jump: Jump<'_>,
) -> Stopping<Option<Node>> {
    let statement = check.here.statement();
    let entries: Vec<Node> = jump.entries.collect();
    match entries[..] {
        [] => Ok(None),
        [entry] => Ok(Some(statement.entry(entry).value)),
        _ => Err(check.error(
            Code::WrongNumberOfArguments,
            at_node(node),
            Message::new("`break` leaves a loop with one value, or with none"),
        )),
    }
}

/// A jump at an end of a part in work: a call of the loop, at its
/// binders, or the tuple its exit gives, with the value of a `break`
/// named where the path closed (`path_end.rs`).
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
            return Err(not_a_jump(check.checker(), node));
        };
        at = outer;
    }
    if jump.breaks {
        // A `break` is said at itself where it makes no type.
        crate::writes::exit_tried(check, jump.call, gives)?;
        // The loop asks what its `break` gives (`language/values.md`,
        // `loop`): a block of no value there names it.
        let place = check.checker.here.place(at_node(node));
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
    // and waits for it (`luminus_checker_unification`, `heads.rs`).
    if let Some(head) = check.frames.get::<InWork>(jump.of).head
        && luminus_checker_unification::heads::waits(&check.asking, head)
        && let Some(on) = luminus_checker_unification::heads::waited_on(&check.asking, head)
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
        let value = check.typing().value(&placeholder)?;
        if let Some(at) = check.checker.rules.converting().waits_on(value)? {
            luminus_checker_unification::heads::stands(check.asking().asking, head, path, at);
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
    let join_type = check.checker.rules.local_type(join);
    if let Some(on) = check.checker.rules.counting().verdict_waits(join_type)? {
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
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, typed, expected)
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
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, typed, expected)
}
