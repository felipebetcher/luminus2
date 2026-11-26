//! The lists a recursion goes down by (`language/syntax.md`, Termination;
//! `language/values.md`, How it ends): the search whose answer the block
//! states and the checker checks with no search (`luminus_checker`,
//! `termination/`).
//!
//! **What it reads.** Each call of a member of the block's cycle, which a
//! member's work told where the block states no lists (`CallsTold`): its
//! caller, its callee, and for each of the callee's parameters the
//! caller's parameters its argument is, each itself or a piece of it.
//! A mention that is no call never comes here: the checker refuses it.
//! A join point is a cycle of one, its calls those inside its function
//! (`JoinCallsTold`), and its list is of its binders alone.
//!
//! **The lists** are found a column at a time, as the lexicographic
//! orders of Bulwahn, Krauss and Nipkow ("Finding lexicographic orders
//! for termination proofs in Isabelle/HOL", 2007). The calls of a part
//! are first split into their strongly connected parts (Tarjan, 1972),
//! each after the parts it reaches: where there are several, each member
//! is given the number of its part as a rank, which every call between
//! two parts goes down by, and each part is ordered on its own. A part
//! that is one is given a column: a parameter of each member such that
//! every call passes, at the callee's, the caller's itself or a piece of
//! it, and one call at least a piece. The calls that pass a piece are
//! done, and what is left is split again. Any column that fits may be
//! taken first, since taking it only removes calls, so lists are found
//! wherever lists exist and no order of the parameters is tried. A part
//! with calls and no column goes down by no list, and the language tries
//! a measure next (`language/values.md`, How it ends).
//!
//! **A column** is a search over the members of the part: each call
//! allows the pairs of the caller's parameter and the callee's that its
//! argument relates, and one call, tried in turn, must pass a piece. An
//! argument that is one parameter fixes the caller's from the callee's,
//! so propagation decides the column (arc consistency, Mackworth,
//! "Consistency in networks of relations", 1977); an argument taken out
//! of several variables, as a value and the index of its type, leaves a
//! choice, tried in order.
//!
//! Time: for a part of M members with at most P parameters and C calls,
//! O(M + C) to split it, and for a column C tries of a propagation of
//! O(C · P²) each where every argument names one parameter; a choice left
//! multiplies by the values left of the member it is made on. At most
//! P + 1 columns along each list. Space: O(M · P + C).

use luminus_checker::{ArgumentRead, CallTold};
use luminus_structures::strongly_connected;
use luminus_terms::Measure;

/// A call of a recursion: its caller and its callee, by their indices,
/// and what each argument is of the caller's parameters.
struct Call<'a> {
    caller: usize,
    callee: usize,
    arguments: &'a [ArgumentRead],
}

/// The list each of the block's `count` members goes down by, by its
/// index, from the calls `calls` of its cycle: none for a member of a
/// part no list goes down by.
pub(crate) fn member_lists(count: usize, calls: &[CallTold]) -> Vec<Option<Vec<Measure>>> {
    let calls: Vec<Call<'_>> = calls
        .iter()
        .map(|call| Call {
            caller: call.caller.index(),
            callee: call.callee.index(),
            arguments: &call.arguments,
        })
        .collect();
    lists(count, &calls)
}

/// The positions of the binders a join point goes down by, from what each
/// call of it inside its function passes: none where no list goes down.
pub(crate) fn join_order(calls: &[Box<[ArgumentRead]>]) -> Option<Vec<u32>> {
    let calls: Vec<Call<'_>> = calls
        .iter()
        .map(|arguments| Call {
            caller: 0,
            callee: 0,
            arguments,
        })
        .collect();
    let list = lists(1, &calls).pop()??;
    // A part of one is never split, so each place of its list is a column.
    list.into_iter()
        .map(|measure| match measure {
            Measure::Parameter(position) => Some(position),
            Measure::Rank(_) => None,
        })
        .collect()
}

/// The list each of `count` functions goes down by, by its index, from the
/// calls `calls` between them: none for one of a part no list goes down
/// by.
fn lists(count: usize, calls: &[Call<'_>]) -> Vec<Option<Vec<Measure>>> {
    let mut lists: Vec<Option<Vec<Measure>>> = vec![Some(Vec::new()); count];
    // The parts still to order: their members and the calls between them.
    let mut work: Vec<(Vec<usize>, Vec<usize>)> =
        vec![((0..count).collect(), (0..calls.len()).collect())];
    while let Some((part, inside)) = work.pop() {
        if inside.is_empty() {
            continue;
        }
        let mut place = vec![usize::MAX; count];
        for (at, &member) in part.iter().enumerate() {
            place[member] = at;
        }
        let mut edges = vec![Vec::new(); part.len()];
        for &at in &inside {
            let call = &calls[at];
            edges[place[call.caller]].push(place[call.callee]);
        }
        let parts = strongly_connected(&edges);
        if parts.len() > 1 {
            let mut rank = vec![0; part.len()];
            for (number, inner) in parts.iter().enumerate() {
                for &at in inner {
                    rank[at] = number;
                    if let Some(list) = &mut lists[part[at]] {
                        list.push(Measure::Rank(number as u32));
                    }
                }
            }
            let mut calls_of: Vec<Vec<usize>> = vec![Vec::new(); parts.len()];
            for &at in &inside {
                let call = &calls[at];
                let from = rank[place[call.caller]];
                if from == rank[place[call.callee]] {
                    calls_of[from].push(at);
                }
            }
            for (inner, inside) in parts.into_iter().zip(calls_of) {
                work.push((inner.into_iter().map(|at| part[at]).collect(), inside));
            }
            continue;
        }
        let Some(column) = column(&part, &place, &inside, calls) else {
            for &member in &part {
                lists[member] = None;
            }
            continue;
        };
        for (at, &member) in part.iter().enumerate() {
            if let Some(list) = &mut lists[member] {
                list.push(Measure::Parameter(column[at]));
            }
        }
        // The calls that pass the parameter itself are left.
        let left: Vec<usize> = inside
            .into_iter()
            .filter(|&at| {
                let call = &calls[at];
                let own = column[place[call.caller]];
                let given = column[place[call.callee]];
                !passes(call, given).any(|(read, piece)| read == own && piece)
            })
            .collect();
        work.push((part, left));
    }
    lists
}

/// What the argument at the callee's parameter `given` of `call` is of
/// the caller's parameters.
fn passes<'a>(call: &Call<'a>, given: u32) -> impl Iterator<Item = (u32, bool)> + 'a {
    call.arguments
        .get(given as usize)
        .into_iter()
        .flat_map(|read| read.iter().copied())
}

/// A column of the part `part`, one strongly connected part of the calls
/// `inside`, each member at its place in `place`: a parameter of each
/// member, by its place in the part, that every call passes as it is or a
/// piece of it, and one call a piece.
fn column(
    part: &[usize],
    place: &[usize],
    inside: &[usize],
    calls: &[Call<'_>],
) -> Option<Vec<u32>> {
    // A member's parameters are those every call of it passes.
    let mut arity = vec![u32::MAX; part.len()];
    for &at in inside {
        let call = &calls[at];
        let callee = place[call.callee];
        arity[callee] = arity[callee].min(call.arguments.len() as u32);
    }
    let domains: Vec<Vec<u32>> = arity
        .iter()
        .map(|&arity| match arity {
            u32::MAX => Vec::new(),
            arity => (0..arity).collect(),
        })
        .collect();
    let relations: Vec<Relation> = inside
        .iter()
        .map(|&at| {
            let call = &calls[at];
            Relation {
                caller: place[call.caller],
                callee: place[call.callee],
                call: at,
                strict: false,
            }
        })
        .collect();
    for witness in 0..relations.len() {
        let mut relations = relations.clone();
        relations[witness].strict = true;
        if let Some(found) = solve(domains.clone(), &relations, calls) {
            return Some(found);
        }
    }
    None
}

/// What one call asks of a column: the pairs of the caller's parameter
/// and the callee's its argument relates, a piece only where `strict`.
#[derive(Clone, Copy)]
struct Relation {
    caller: usize,
    callee: usize,
    call: usize,
    strict: bool,
}

impl Relation {
    /// Whether the caller's parameter `own` and the callee's `given` fit.
    fn allows(self, calls: &[Call<'_>], own: u32, given: u32) -> bool {
        passes(&calls[self.call], given).any(|(read, piece)| read == own && (piece || !self.strict))
    }
}

/// A value of each domain that every relation allows, the least in order
/// at each choice: propagation, then a choice on the member with the
/// fewest values left, tried in turn. O(the relations · the parameters²)
/// for each propagation.
fn solve(domains: Vec<Vec<u32>>, relations: &[Relation], calls: &[Call<'_>]) -> Option<Vec<u32>> {
    let mut stack = vec![domains];
    while let Some(mut domains) = stack.pop() {
        if !propagated(&mut domains, relations, calls) {
            continue;
        }
        let open = (0..domains.len())
            .filter(|&at| domains[at].len() > 1)
            .min_by_key(|&at| (domains[at].len(), at));
        let Some(open) = open else {
            return Some(domains.iter().map(|domain| domain[0]).collect());
        };
        // Pushed last to first, so the least is tried first.
        for &value in domains[open].iter().rev() {
            let mut chosen = domains.clone();
            chosen[open] = vec![value];
            stack.push(chosen);
        }
    }
    None
}

/// Takes out of each domain each value no relation can pair, until none
/// changes: false where a domain is left empty.
fn propagated(domains: &mut [Vec<u32>], relations: &[Relation], calls: &[Call<'_>]) -> bool {
    let mut changed = true;
    while changed {
        changed = false;
        for &relation in relations {
            let (caller, callee) = (relation.caller, relation.callee);
            if caller == callee {
                let before = domains[caller].len();
                domains[caller].retain(|&own| relation.allows(calls, own, own));
                changed |= domains[caller].len() != before;
            } else {
                let givens = domains[callee].clone();
                let before = domains[caller].len();
                domains[caller].retain(|&own| {
                    givens
                        .iter()
                        .any(|&given| relation.allows(calls, own, given))
                });
                changed |= domains[caller].len() != before;
                let owns = domains[caller].clone();
                let before = domains[callee].len();
                domains[callee]
                    .retain(|&given| owns.iter().any(|&own| relation.allows(calls, own, given)));
                changed |= domains[callee].len() != before;
            }
            if domains[caller].is_empty() || domains[callee].is_empty() {
                return false;
            }
        }
    }
    true
}
