//! How the definitions of a block end: which cycles of calls are whole,
//! and the list each definition goes down by
//! (`language/syntax.md`, Termination; `luminus_kernel`,
//! `termination.rs`).
//!
//! **Closing.** The rules log each mention, in a body, of a definition
//! of the block whose cycle is not whole. When a statement gives a body,
//! the definitions that are open, written and not whole, are looked at:
//! the strongly connected parts of "the body of `a` mentions `b`"
//! (Tarjan, "Depth-first search and linear graph algorithms", 1972), each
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
//! Time: to close, O(the open definitions and their mentions) for each
//! body an open definition waited for, and O(its mentions) for any
//! other. To find the lists of a part of C calls whose definitions have
//! at most P parameters, O(P · C) for a column and at most P + 1
//! columns. Space: the mentions of the open definitions.

use std::collections::{HashMap, HashSet};

use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_kernel::{CycleMention, Passed};
use luminus_structures::WordBuildHasher;
use luminus_terms::{Declaration, Measure, Member, Read};

use crate::elaboration::Ck;
use crate::names::Place;

type Mention = CycleMention<Option<Place>>;

/// The cycles of calls of the block in work.
#[derive(Default)]
pub(crate) struct Cycles {
    /// Whether the cycle of each member is whole, by the member.
    whole: Vec<bool>,
    /// The definitions that have their bodies and are not whole, in the
    /// order written.
    open: Vec<Member>,
    /// The mentions each open definition makes of definitions that were
    /// not whole.
    mentions: HashMap<Member, Vec<Mention>, WordBuildHasher>,
    /// The members with no body yet that an open definition mentions.
    awaited: HashSet<Member, WordBuildHasher>,
}

impl Cycles {
    pub(crate) fn whole(&self, member: Member) -> bool {
        self.whole.get(member.index()).copied().unwrap_or(false)
    }
}

/// Takes in the bodies a statement gave, with the mentions the rules
/// logged for them, and closes each cycle that is whole now.
pub(crate) fn bodies_written(check: &mut Ck<'_>, bodies: &[Member], mentions: Vec<Mention>) {
    let run = check.run_mut();
    let mut waited_for = false;
    for &member in bodies {
        waited_for |= run.cycles.awaited.remove(&member);
        run.cycles.open.push(member);
    }
    for mention in mentions {
        if !bodies.contains(&mention.callee)
            && matches!(
                run.builder.declaration(mention.callee),
                Some(Declaration::Declared { .. })
            )
        {
            run.cycles.awaited.insert(mention.callee);
        }
        run.cycles
            .mentions
            .entry(mention.caller)
            .or_default()
            .push(mention);
    }
    if waited_for {
        let open = run.cycles.open.clone();
        close(check, &open);
    } else {
        close(check, bodies);
    }
}

/// Closes what is left when the block ends: a member that never got its
/// body is assumed by then, and holds no one back.
pub(crate) fn block_ends(check: &mut Ck<'_>) {
    let open = check.run().cycles.open.clone();
    close(check, &open);
}

/// Closes each strongly connected part of the candidates that reaches
/// only definitions that are whole or close with it.
fn close(check: &mut Ck<'_>, candidates: &[Member]) {
    if candidates.is_empty() {
        return;
    }
    let run = check.run_mut();
    let index: HashMap<Member, usize, WordBuildHasher> = candidates
        .iter()
        .enumerate()
        .map(|(at, member)| (*member, at))
        .collect();
    // The candidates each candidate mentions, and whether it mentions a
    // definition that cannot close now.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); candidates.len()];
    let mut held: Vec<bool> = vec![false; candidates.len()];
    for (at, member) in candidates.iter().enumerate() {
        for mention in run.cycles.mentions.get(member).map_or(&[][..], |all| all) {
            if let Some(&to) = index.get(&mention.callee) {
                edges[at].push(to);
                continue;
            }
            held[at] |= match run.builder.declaration(mention.callee) {
                Some(Declaration::Definition { .. }) => !run.cycles.whole(mention.callee),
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
fn close_part(check: &mut Ck<'_>, members: &[Member]) {
    let run = check.run_mut();
    let index: HashMap<Member, usize, WordBuildHasher> = members
        .iter()
        .enumerate()
        .map(|(at, member)| (*member, at))
        .collect();
    let mut calls = Vec::new();
    let mut failed = false;
    for (at, member) in members.iter().enumerate() {
        for mention in run.cycles.mentions.remove(member).unwrap_or_default() {
            let Some(&to) = index.get(&mention.callee) else {
                continue;
            };
            let place = mention.place.unwrap_or(run.places[member.index()]);
            match mention.call {
                Some(passed) => calls.push(Call {
                    caller: at,
                    callee: to,
                    passed,
                    place,
                }),
                None => {
                    failed = true;
                    run.diagnostics.push(Diagnostic::new(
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
    // In the order of the source: the call blamed is the first.
    calls.sort_by_key(|call| call.place.statement);
    let lists = if failed {
        None
    } else {
        match lists(members.len(), &calls) {
            Ok(lists) => Some(lists),
            Err(left) => {
                run.diagnostics.push(not_smaller(&calls, &left));
                None
            }
        }
    };
    run.cycles.open.retain(|member| !index.contains_key(member));
    let mut closed_one = false;
    match lists {
        Some(lists) => {
            let cycle: Vec<(Member, &[Measure])> = members
                .iter()
                .zip(&lists)
                .map(|(member, list)| (*member, &list[..]))
                .collect();
            run.builder.close_cycle(&cycle);
            closed_one = true;
            for member in members {
                if run.cycles.whole.len() <= member.index() {
                    run.cycles.whole.resize(member.index() + 1, false);
                }
                run.cycles.whole[member.index()] = true;
            }
        }
        None => {
            for &member in members {
                run.builder.assume(member);
            }
        }
    }
    if closed_one {
        // What was found while these did not unfold may be found
        // otherwise now.
        check.position_moved();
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
fn lists(count: usize, calls: &[Call]) -> Result<Vec<Vec<Measure>>, Vec<usize>> {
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
            return Err(inside);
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
        let place: HashMap<usize, usize, WordBuildHasher> =
            part.iter().enumerate().map(|(at, of)| (*of, at)).collect();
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
fn fits_a_column(
    part: &[usize],
    inside: &[usize],
    calls: &[Call],
    column: &mut [Option<u32>],
) -> bool {
    let mut into: HashMap<usize, Vec<usize>, WordBuildHasher> = HashMap::default();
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

/// The strongly connected parts of a graph, each after the parts it
/// reaches (Tarjan 1972), with a stack of its own. O(nodes + edges).
fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const NEW: usize = usize::MAX;
    let count = edges.len();
    let mut number = vec![NEW; count];
    let mut low = vec![0; count];
    let mut on_stack = vec![false; count];
    let mut stack = Vec::new();
    let mut parts = Vec::new();
    let mut next = 0;
    // A node and how many of its edges were followed.
    let mut walk: Vec<(usize, usize)> = Vec::new();
    for root in 0..count {
        if number[root] != NEW {
            continue;
        }
        walk.push((root, 0));
        while let Some(&mut (node, ref mut followed)) = walk.last_mut() {
            if *followed == 0 {
                number[node] = next;
                low[node] = next;
                next += 1;
                stack.push(node);
                on_stack[node] = true;
            }
            if let Some(&to) = edges[node].get(*followed) {
                *followed += 1;
                if number[to] == NEW {
                    walk.push((to, 0));
                } else if on_stack[to] {
                    low[node] = low[node].min(number[to]);
                }
                continue;
            }
            walk.pop();
            if let Some(&(parent, _)) = walk.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == number[node] {
                let mut part = Vec::new();
                while let Some(top) = stack.pop() {
                    on_stack[top] = false;
                    part.push(top);
                    if top == node {
                        break;
                    }
                }
                parts.push(part);
            }
        }
    }
    parts
}
