//! Proof by cases (`language/proofs.md`, Decided holes, Cases): the stage
//! of the driver (`driver.rs`) asked where neither the decider of a
//! goal's head nor a contradiction in scope proves it, and the goal or a
//! hypothesis waits on a `match`.
//!
//! **What a decider names** (`goal::Split`) is split first. A
//! variable an inverted call waits on (`inverse`, `language/proofs.md`,
//! Decided equality, Inversion) is split whatever splits it comes from:
//! every case but one gives the call another head than the value it is
//! equal to, so disjointness refutes it, and the tree does not widen.
//! The condition of a rule of computation the decider neither proved nor
//! refuted (`conditional.rs`) is split on its decision (`split_decision`):
//! the rule, or the rule of the opposite condition, is read in each
//! branch. One with no decision, as `FilledCells(cells)`, is split on
//! what it waits on: its values are the first the walk below reads, and
//! the rule is read again in each branch. Two numbers that would make
//! two calls one and that neither the closure nor the arithmetic proves
//! equal are split on the decision of their equation, last: theory
//! combination for the integers, which are not convex. A proposition is split on its decision once on a path.
//!
//! **Which `match`.** One walk over the goal and the types of the
//! hypotheses, each part read at its weak head and each value once, not
//! under a binder (`waited`): the scrutinee of each `match` a value waits
//! on, through the arguments of calls and constructors and the values a
//! neutral eliminates. The first variable is split. Where there is none,
//! the first other value is taken over by a new variable `s`, with
//! `Equal(e, s)` and each hypothesis that reads `e` read over `s` where
//! it types so (`over_variable`), the goal too, and `s` is split. A
//! binder the goal opened in which the walk found `e` is read at the weak
//! heads the walk read on its way there, so one that reads `e` only once
//! a call in it unfolds is read over `s` too; a fact of the scope is read
//! as written, since at what a definition unfolds to it would be split
//! without end (`generalized`), as Lean's `split` generalizes the
//! discriminant of a `match`. A variable the search made, as a binder
//! the goal opened, is no name of the scope, and is written as itself
//! where a hypothesis read over `s` reads it beside `e`. The walk reads
//! what the decider read first, where it says, then the binders the goal
//! opened that it did not read. The proof is the `match` on
//! `e` itself, whose motive takes the hypotheses read over its variable
//! and whose branches have the rule's own `Equal(e, .C(fields))` for the
//! equation: `(match e { .C(..) { function (h1: H1(.C(..)), ..) { .. } }
//! })(h1, ..)` (`luminus_rules`, `TakenOver`). A `match` on a value that
//! waits is stuck, so the proof is written back as it was checked; the
//! function of `s` called on `e` would reduce, and its binders would hold
//! the hypotheses at their types over `e`. A value taken over at another
//! type than its own, an array by the list of its cells, is no scrutinee
//! of the rule of a `match`, and its proof stays that function, called on
//! `e`, `.Reflexivity` and the proofs of the hypotheses.
//!
//! **The split.** Every constructor of the former of the type is asked of
//! the rules' probe, the unification of `match` (`Check::probe`): one
//! that does not fit has no branch, so a type with indices splits as its
//! `match` does. In each branch the variable is that constructor at new
//! fields, each equation the rule binds a hypothesis for there is one of
//! the branch (`case_bound`), the goal and the hypotheses that wait on it compute under the
//! refinement, and the goal is asked of the driver again
//! (`driver::proved`): the decider of its head, a contradiction, cases.
//! The decider is asked at each node before it splits, as DPLL(T) asks
//! the theory of each partial assignment, so a split goes on only in a
//! branch that is not proved. A branch not proved fails the goal: every
//! variable the problem waits on is split on every path that needs it, so
//! which is split first changes the size of the tree and not the answer.
//! The term is the `match` on the variable (`ProofPart::Cases`), whose
//! motive reads the variable as the branch's refinement reads it.
//!
//! **What is split again.** A field a split made is split again only at a
//! former none of the splits it comes from had (`Within::made`), and a
//! value taken over is not taken over again under itself
//! (`Within::taken`). So the splits are those of the terms of the
//! problem and of what their constructors hold, not of what a recursion
//! unfolds to: `power_of_two(x)` splits `x`, and not the `x - 1` its
//! successor case computes to. Every search ends with no budget, as
//! SMT solvers split a datatype only at the terms of the problem. A case
//! deeper is written by hand: a `match` in the source gives fields no
//! split made.
//!
//! **Bounds before the product.** Where the decider read atoms
//! (`Failure::Refuted`, `read`), each atom that is a `match` on a
//! variable and computes to a closed number in every case gives its least
//! and greatest value as facts, each proved by cases, and the goal is
//! asked once with them (`by_bounds`): ten independent `match`es of three
//! cases cost thirty branches, not 3^10. The split of the product is
//! asked only where those facts do not prove the goal. This is the
//! theory propagation of an SMT solver: what holds in every case of one
//! split is learned once, and the cases of different splits are not
//! multiplied.
//!
//! **The budget.** The stage is bounded as a whole: the goal the driver
//! asks and every goal asked while it is, its branches, its bounds and
//! the searches of the arithmetic in them, spend one budget
//! (`view.rs`, `QuestionBudget`): `Limits::splits` counts the questions
//! cases ask, and `Limits::operations` the operations of every search.
//! Passed, the goal is LUS9002. Cases are asked of an answer only: a
//! failure where the goal or a hypothesis reads an unknown not solved yet
//! waits (`driver.rs`, `proved`).
//!
//! Time: the bounds, a probe and a weak head for each case of each atom
//! read, and a part of the goal for each fact; the walk, O(the values
//! read); then a probe and the driver's question at each node, the nodes
//! at most the budget. Space: the proof, one branch for each node.

use luminus_checker_asking::shapes::ConstructorHead;
use luminus_checker_asking::shapes::Former;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::enumerations::DecisionForm;
use luminus_rules::terms::ConstructorNumber;
use std::rc::Rc;

use luminus_rules::{
    Budget, EliminationShape, HeadShape, Local, ProofCase, ProofPart, ProofStep, Shape, Value,
};

use crate::answer::{Answer, Failure, Proof};
use crate::driver::When;
use crate::goal::{Goal, Within};
use crate::view::Searching;
use crate::{answer, driver, goal};
use luminus_checker_asking::shapes::{constructor_head, former_of};
use luminus_checker_state::checker::{Reading as _, Stopping};
use luminus_names::role_table::Role;
use luminus_structures::Set;

/// What a value waits on by a `match`: a variable, or a value with the
/// root the walk found it from and the values it read at their weak head
/// on its way there, outermost first, each with the weak head it read,
/// which that root is read over the variable at (`over_variable`).
#[derive(Clone)]
pub enum Waited {
    Variable(Local),
    Value {
        value: Value,
        root: Value,
        through: Vec<(Value, Value)>,
    },
}

/// The goal decided by cases on what it or a hypothesis waits on: the
/// proof, the answer of the first branch not proved, or none where
/// nothing is split.
pub(crate) fn split(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    when: When,
    read: &[Value],
    named: &[goal::Split],
    head: &mut Option<answer::Refutation>,
) -> Stopping<Option<Answer>> {
    let hypotheses = goal.hypotheses(check)?;
    let (made, taken, decided): (Vec<_>, Vec<_>, Vec<_>) = match goal.within() {
        Some(within) => (
            within.made.clone(),
            within.taken.clone(),
            within.decided.clone(),
        ),
        None => (Vec::new(), Vec::new(), Vec::new()),
    };
    let bounded = goal.within().is_some_and(|within| within.bounded);
    // The splits the decider names, first. A condition with no decision
    // is split on what it waits on, its values the first the walk reads.
    let mut conditions = Vec::new();
    for &split in named {
        match split {
            goal::Split::Inverted(variable) => {
                if check
                    .checker
                    .rules
                    .converting()
                    .local_value(variable)
                    .is_some()
                {
                    continue;
                }
                let type_ = check.checker.rules.local_type(variable);
                let (Some(former), Some(count)) = (
                    former_of(&mut check.asking(), type_)?,
                    check.typing().constructors_split(type_)?,
                ) else {
                    continue;
                };
                let ancestry: Rc<[Former]> = made
                    .iter()
                    .find(|(local, _)| *local == variable)
                    .map_or_else(|| Rc::from([]), |(_, ancestry)| ancestry.clone());
                let base = Within {
                    hypotheses,
                    made,
                    taken,
                    bounded,
                    decided,
                };
                let split = Split {
                    variable,
                    type_,
                    count,
                    former,
                    ancestry,
                };
                return split_variable(check, goal, when, goal.type_(), base, split).map(Some);
            }
            goal::Split::Condition(condition) => {
                let base = Within {
                    hypotheses: hypotheses.clone(),
                    made: made.clone(),
                    taken: taken.clone(),
                    bounded,
                    decided: decided.clone(),
                };
                if crate::decisions::decision_value(check, goal.at(), condition)?.is_none() {
                    conditions.push(condition);
                    continue;
                }
                if let Some(answer) = split_decision(check, goal, when, base, condition, head)? {
                    return Ok(Some(answer));
                }
            }
            // Split last, where nothing else is.
            goal::Split::Equality { .. } => {}
        }
    }
    // What the decider read, where it says, then the binders the goal
    // opened that it did not read, where it says which it read: they are
    // of the goal, and one no procedure reads, as an equation of two
    // heads, may wait on a `match` too. Else the goal and the hypotheses
    // whole.
    let first: Vec<Value> = match read {
        [] => std::iter::once(goal.type_())
            .chain(hypotheses.iter().map(|&(_, type_)| type_))
            .collect(),
        read => read.to_vec(),
    };
    let unread: Vec<Value> = match (read, head.as_ref().and_then(|head| head.hypotheses_read())) {
        ([_, ..], Some(read_hypotheses)) => goal
            .parameters()
            .map(|&(_, type_, _)| type_)
            .filter(|type_| !read_hypotheses.contains(type_))
            .collect(),
        _ => Vec::new(),
    };
    if !bounded && let Some(answer) = by_bounds(check, goal, read)? {
        return Ok(Some(answer));
    }
    let base = Within {
        hypotheses,
        made,
        taken,
        bounded,
        decided,
    };
    for roots in [&conditions, &first, &unread] {
        if roots.is_empty() {
            continue;
        }
        let found = waited(check, roots)?;
        if let Some(answer) = split_found(check, goal, when, &found, &base)? {
            return Ok(Some(answer));
        }
    }
    let Within {
        hypotheses,
        made,
        taken,
        bounded,
        decided,
    } = base;
    // Two numbers the procedures did not decide, last: theory combination
    // for the integers, which are not convex.
    for &named in named {
        let goal::Split::Equality { of, left, right } = named else {
            continue;
        };
        let Some(equation) = luminus_checker_asking::library::equation_goal(
            &mut check.asking(),
            goal.at(),
            [of, left, right],
        )?
        else {
            continue;
        };
        let base = Within {
            hypotheses: hypotheses.clone(),
            made: made.clone(),
            taken: taken.clone(),
            bounded,
            decided: decided.clone(),
        };
        if let Some(answer) = split_decision(check, goal, when, base, equation, head)? {
            return Ok(Some(answer));
        }
    }
    Ok(None)
}

/// The goal split on the first of what the walk found that splits: a
/// variable whose type has constructors, then a value taken over by a
/// variable (`generalized`). None where none splits.
fn split_found(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    when: When,
    found: &[Waited],
    base: &Within,
) -> Stopping<Option<Answer>> {
    for waits in found {
        let &Waited::Variable(variable) = waits else {
            continue;
        };
        let type_ = check.checker.rules.local_type(variable);
        let Some(former) = former_of(&mut check.asking(), type_)? else {
            continue;
        };
        let ancestry: Rc<[Former]> = base
            .made
            .iter()
            .find(|(local, _)| *local == variable)
            .map_or_else(|| Rc::from([]), |(_, ancestry)| ancestry.clone());
        if ancestry.contains(&former) {
            continue;
        }
        let Some(count) = check.typing().constructors_split(type_)? else {
            continue;
        };
        let split = Split {
            variable,
            type_,
            count,
            former,
            ancestry,
        };
        return split_variable(check, goal, when, goal.type_(), base.clone(), split).map(Some);
    }
    for waits in found {
        // A variable whose own type has no constructors to split is split as the
        // value it is, taken over by a variable of the type the `match`
        // takes it at: an array as the list of its cells
        // (`Check::matched_type`).
        let (scrutinee, through) = match waits {
            Waited::Value {
                value,
                root,
                through,
            } => (*value, Some((*root, through.as_slice()))),
            &Waited::Variable(variable) => {
                let own = check.checker.rules.local_type(variable);
                if check.typing().constructors_split(own)?.is_some() {
                    continue;
                }
                (Value::Local(variable), None)
            }
        };
        let mut seen = false;
        for &before in &base.taken {
            if check.asking().converts_where_it_stands(before, scrutinee)? {
                seen = true;
                break;
            }
        }
        if seen {
            continue;
        }
        let Some(type_) = check.checker.rules.converting().matched_type(scrutinee)? else {
            continue;
        };
        let Some(former) = former_of(&mut check.asking(), type_)? else {
            continue;
        };
        let Some(count) = check.typing().constructors_split(type_)? else {
            continue;
        };
        if let Some(answer) = generalized(
            check,
            goal,
            when,
            base.clone(),
            (scrutinee, through, type_, count, former),
        )? {
            return Ok(Some(answer));
        }
    }
    Ok(None)
}

/// The goal decided with the bounds of the atoms its decider read, where
/// those are found by cases (`language/proofs.md`, Decided holes,
/// Cases): an atom that is a `match` on a variable and computes to a
/// closed number in every case is at least its least value and at most
/// its greatest, each a part of the goal decided by cases, a step that
/// names its proof; then the goal is asked again with them, and no bound
/// is sought again under it. None where no atom has bounds or the goal
/// is not proved with them. So independent `match`es cost the sum of
/// their cases, not the product, where their bounds are enough.
fn by_bounds(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    read: &[Value],
) -> Stopping<Option<Answer>> {
    let mut facts = Vec::new();
    for &atom in read {
        let Some((least, greatest)) = bounds(check, atom)? else {
            continue;
        };
        if let Some(least) = least {
            facts.extend(luminus_checker_asking::library::offered_applied(
                &mut check.asking(),
                Role::NaturalLessOrEqual,
                &[least, atom],
            )?);
        }
        facts.extend(luminus_checker_asking::library::offered_applied(
            &mut check.asking(),
            Role::NaturalLessOrEqual,
            &[atom, greatest],
        )?);
    }
    if facts.is_empty() {
        return Ok(None);
    }
    let mut steps = Vec::new();
    let mut more = Vec::with_capacity(facts.len());
    for fact in facts {
        if !spent(check, goal)? {
            return Ok(Some(Answer::Fails(Failure::Stopped(Budget::Splits))));
        }
        if let Answer::Proved(proof) = goal.part_bounded(check, fact, &[], true)? {
            let value = proof.placed(&mut steps);
            let named = check.checker.rules.writing().proof_binder(fact);
            steps.push(ProofStep {
                type_: ProofPart::Value(fact),
                value,
                names: Some(named),
            });
            more.push((Value::Local(named), fact));
        }
    }
    if more.is_empty() {
        return Ok(None);
    }
    Ok(match goal.part_bounded(check, goal.type_(), &more, true)? {
        Answer::Proved(proof) => {
            let result = proof.placed(&mut steps);
            Some(Answer::Proved(Proof { steps, result }))
        }
        Answer::Fails(_) | Answer::NotMine | Answer::Waits(_) => None,
    })
}

/// The least value of an atom, none where it is zero, and its greatest.
type Bounds = (Option<Value>, Value);

/// The least and the greatest value of an atom of the `Natural` that is
/// a `match` on a variable and computes to a closed number under each
/// constructor that fits: each the value in its case, the least none
/// where it is zero. None for any other atom. O(the constructors), a
/// probe and a weak head each.
fn bounds(check: &mut Searching<'_, '_>, atom: Value) -> Stopping<Option<Bounds>> {
    let Some((variable, type_, count)) = waited_variable(&mut check.asking(), atom)? else {
        return Ok(None);
    };
    let environment = check.checker.rules.writer().environment_now();
    let mut least: Option<(Vec<u32>, Value)> = None;
    let mut greatest: Option<(Vec<u32>, Value)> = None;
    for number in luminus_rules::terms::ConstructorNumber::each(count) {
        let asked = (type_, Value::Local(variable), number, environment);
        let Some(words) = luminus_rules::Typing::probing(check, asked, |check, _| {
            match check.checker.rules.converting().weak_head(atom) {
                Ok(value) => check
                    .checker
                    .rules
                    .converting()
                    .closed_natural(value)
                    .map(|words| words.map(|w| (w, value))),
                Err(wrong) => Err(wrong),
            }
        })?
        else {
            continue;
        };
        let Some((words, value)) = words? else {
            return Ok(None);
        };
        if least.as_ref().is_none_or(|(at, _)| below(&words, at)) {
            least = Some((words.clone(), value));
        }
        if greatest.as_ref().is_none_or(|(at, _)| below(at, &words)) {
            greatest = Some((words, value));
        }
    }
    let (Some((least_words, least)), Some((_, greatest))) = (least, greatest) else {
        return Ok(None);
    };
    let zero = least_words.iter().all(|&word| word == 0);
    Ok(Some(((!zero).then_some(least), greatest)))
}

/// Whether one number in words, the least first, is below another.
fn below(left: &[u32], right: &[u32]) -> bool {
    let length = |words: &[u32]| {
        words
            .iter()
            .rposition(|&word| word != 0)
            .map_or(0, |at| at + 1)
    };
    let (left, right) = (&left[..length(left)], &right[..length(right)]);
    match left.len().cmp(&right.len()) {
        std::cmp::Ordering::Equal => left.iter().rev().lt(right.iter().rev()),
        ordering @ (std::cmp::Ordering::Less | std::cmp::Ordering::Greater) => ordering.is_lt(),
    }
}

/// One question of the budget of cases of the question in work spent:
/// whether one was left (`goal::budget`).
fn spent(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<bool> {
    Ok(crate::goal::budget(check, goal)?.split())
}

/// The variable with no value a value waits on by a `match` at its weak
/// head, its type, and how many constructors that type splits into;
/// none for any other value. What `bounds` and `inverse` probe.
fn waited_variable(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    value: Value,
) -> Stopping<Option<(Local, Value, usize)>> {
    let weak = check.checker.rules.converting().weak_head(value)?;
    let Some(neutral) = luminus_checker_asking::shapes::stuck(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        weak,
    )?
    else {
        return Ok(None);
    };
    let shape = check.checker.rules.neutral(neutral);
    let (Some(_), None, Some(variable)) = (
        shape.elimination.and_then(EliminationShape::case),
        shape.of,
        shape.head.local(),
    ) else {
        return Ok(None);
    };
    if check
        .checker
        .rules
        .converting()
        .local_value(variable)
        .is_some()
    {
        return Ok(None);
    }
    let type_ = check.checker.rules.local_type(variable);
    Ok(check
        .typing()
        .constructors_split(type_)?
        .map(|count| (variable, type_, count)))
}

/// The scrutinees of the `match`es the values wait on, in the order the
/// walk meets them: each value read at its weak head once, through the
/// arguments of a call or a constructor, the fields of a tuple and the
/// value a neutral eliminates, and not under a binder. Of a scrutinee
/// that is no variable, the values on the way to it whose weak head is
/// another value, outermost first: where it was found. O(the values
/// read, and the depth of each scrutinee found).
// tidy(decides shape): the walk for what a value waits on by a `match`, through every head
// tidy(ends): each value once, by `seen`
pub fn waited(check: &mut Searching<'_, '_>, roots: &[Value]) -> Stopping<Vec<Waited>> {
    let mut seen = Set::default();
    let mut found = Vec::new();
    // Each value read, its weak head, and the one read before it whose
    // part it is.
    let mut read: Vec<(Value, Value, Option<usize>)> = Vec::new();
    let mut work: Vec<(Value, Option<usize>)> =
        roots.iter().rev().map(|&root| (root, None)).collect();
    while let Some((value, parent)) = work.pop() {
        if !seen.insert(value) {
            continue;
        }
        let weak = check.checker.rules.converting().weak_head(value)?;
        if weak != value && !seen.insert(weak) {
            continue;
        }
        let at = read.len();
        read.push((value, weak, parent));
        // The root of the walk to here, and the values read at their weak
        // head from it to here, each with the weak head read.
        let through = |read: &[(Value, Value, Option<usize>)]| {
            let mut through = Vec::new();
            let mut on = Some(at);
            let mut root = value;
            while let Some(index) = on {
                let (value, weak, parent) = read[index];
                if weak != value {
                    through.push((value, weak));
                }
                root = value;
                on = parent;
            }
            through.reverse();
            (root, through)
        };
        let mut next = Vec::new();
        match check.typing().shape(weak)?.0 {
            Shape::Neutral(neutral) => {
                let shape = check.checker.rules.neutral(neutral);
                match shape.elimination {
                    Some(EliminationShape::Case(..)) => match (shape.of, shape.head) {
                        (None, HeadShape::Local(local)) => {
                            if check
                                .checker
                                .rules
                                .converting()
                                .local_value(local)
                                .is_none()
                            {
                                found.push(Waited::Variable(local));
                            }
                        }
                        (Some(of), _) => {
                            let (root, through) = through(&read);
                            found.push(Waited::Value {
                                value: Value::Neutral(of),
                                root,
                                through,
                            });
                        }
                        // A member with no body is read by rules that
                        // need its arguments as constructors: a
                        // variable among them is one it waits on.
                        (None, HeadShape::Member(given)) => {
                            let (root, through) = through(&read);
                            found.push(Waited::Value {
                                value: given,
                                root,
                                through,
                            });
                            if let Some((_, Some(arguments))) =
                                check.typing().shape(given)?.0.member_applied()
                            {
                                for position in 0..arguments.count() {
                                    let argument = check
                                        .checker
                                        .rules
                                        .converting()
                                        .argument_at(arguments, position)?;
                                    if let Some(local) = check.typing().shape(argument)?.0.local()
                                        && check
                                            .checker
                                            .rules
                                            .converting()
                                            .local_value(local)
                                            .is_none()
                                    {
                                        found.push(Waited::Variable(local));
                                    }
                                }
                            }
                        }
                        _ => {}
                    },
                    Some(EliminationShape::Apply(arguments)) => {
                        for position in 0..arguments.count() {
                            next.push(
                                check
                                    .checker
                                    .rules
                                    .converting()
                                    .argument_at(arguments, position)?,
                            );
                        }
                    }
                    _ => {}
                }
                if let Some(of) = shape.of {
                    next.push(Value::Neutral(of));
                }
            }
            Shape::Rigid(_, Some(arguments)) | Shape::Tuple(arguments) => {
                for position in 0..arguments.count() {
                    next.push(
                        check
                            .checker
                            .rules
                            .converting()
                            .argument_at(arguments, position)?,
                    );
                }
            }
            Shape::Constructed(_, node) => {
                let arguments = node.arguments();
                for position in 0..arguments.count() {
                    next.push(
                        check
                            .checker
                            .rules
                            .converting()
                            .argument_at(arguments, position)?,
                    );
                }
            }
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Rigid(..)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_) => {}
        }
        work.extend(next.into_iter().rev().map(|value| (value, Some(at))));
    }
    Ok(found)
}

/// The root a scrutinee was found in, and the values on the way read at
/// their weak head, each with it (`Waited::Value`); none for a variable.
type Through<'a> = Option<(Value, &'a [(Value, Value)])>;

/// A variable a proof by cases takes apart: its type, how many
/// constructors the probe is asked of, its former, and the formers of
/// the splits it comes from.
struct Split {
    variable: Local,
    type_: Value,
    count: usize,
    former: Former,
    ancestry: Rc<[Former]>,
}

/// One branch for each constructor that fits, the variable refined to it
/// at new fields, in which `motive` is asked of the driver again under
/// what `base` holds and the fields. The proof is the `match` on the
/// variable at `motive`.
// tidy(drops_error): the case a refuted branch fails in, read for the words of its message: the
// answer itself is handed on whole
fn split_variable(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    when: When,
    motive: Value,
    base: Within,
    split: Split,
) -> Stopping<Answer> {
    let Split {
        variable,
        type_,
        count,
        former,
        ancestry,
    } = split;
    let below: Rc<[Former]> = ancestry
        .iter()
        .copied()
        .chain(std::iter::once(former))
        .collect();
    let environment = check.checker.rules.writer().environment_now();
    let mut branches = Vec::with_capacity(count);
    for number in luminus_rules::terms::ConstructorNumber::each(count) {
        if !spent(check, goal)? {
            return Ok(Answer::Fails(Failure::Stopped(Budget::Splits)));
        }
        let asked = (type_, Value::Local(variable), number, environment);
        let Some(probed) = luminus_rules::Typing::probing(check, asked, |check, probe| {
            let Some(bound) = case_bound(&mut check.asking(), probe)? else {
                return Ok(None);
            };
            let mut hypotheses = base.hypotheses.clone();
            let mut made = base.made.clone();
            for &field in &bound.fields {
                hypotheses.push((Value::Local(field), check.checker.rules.local_type(field)));
                made.push((field, below.clone()));
            }
            for &hypothesis in &bound.hypotheses {
                hypotheses.push((
                    Value::Local(hypothesis),
                    check.checker.rules.local_type(hypothesis),
                ));
            }
            let within = Within {
                hypotheses,
                made,
                taken: base.taken.clone(),
                bounded: base.bounded,
                decided: base.decided.clone(),
            };
            let answer = check.nested(|check| {
                let (at_head, decider) = driver::at_head(check, motive)?;
                let branch = goal.branch(at_head, within);
                Ok::<_, luminus_checker_state::checker::Stop>(
                    driver::proved(check, &branch, decider, when)?.answer,
                )
            });
            let answer = answer.map(|answer| answer.of_branch(check.checker));
            // A branch that fails says the case it fails in: the variable as
            // the branch refined it.
            let case = match &answer {
                Ok(Answer::Fails(Failure::Refuted(_))) => {
                    let refined = check
                        .checker
                        .rules
                        .converting()
                        .weak_head(Value::Local(variable))?;
                    Some(luminus_checker_report::printer::printed(
                        check.checker,
                        refined,
                    ))
                }
                _ => None,
            };
            Ok::<_, luminus_checker_state::checker::Stop>(Some((bound, answer, case)))
        })?
        else {
            continue;
        };
        let Some((bound, answer, case)) = probed? else {
            return Ok(Answer::NotMine);
        };
        match answer? {
            Answer::Proved(proof) => branches.push(ProofCase {
                number,
                fields: bound.fields,
                hypotheses: bound.hypotheses,
                steps: proof.steps,
                result: proof.result,
            }),
            Answer::Fails(Failure::Refuted(refutation)) => {
                let name =
                    luminus_checker_report::printer::printed(check.checker, Value::Local(variable));
                let asked = luminus_checker_report::printer::printed(check.checker, motive);
                return Ok(in_case(check.checker, refutation, (name, case), asked));
            }
            other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => return Ok(other),
        }
    }
    Ok(Answer::Proved(Proof {
        steps: Vec::new(),
        result: ProofPart::Cases {
            scrutinee: variable,
            motive: Box::new(ProofPart::Value(motive)),
            branches,
            over: None,
        },
    }))
}

/// What a branch of a proof by cases binds where the probe of its
/// constructor stands: its fields, and a new variable for each hypothesis
/// the rule binds after them, of the `Equal` of its equation
/// (`Probe::hypotheses`). The writer states these and no others
/// (`luminus_rules`, `writer/proof.rs`). None where a field is no
/// variable, or a hypothesis is bound and no declaration plays `Equal`.
/// O(the fields and the hypotheses).
pub fn case_bound(
    check: &mut Asking<'_, '_>,
    probe: &luminus_rules::Probe,
) -> Stopping<Option<CaseBound>> {
    let fields = probe.fields.clone();
    let mut hypotheses = Vec::with_capacity(probe.hypotheses.len());
    for equation in &probe.hypotheses {
        let Some(equal) = check.checker.members.offered(Role::Equal) else {
            return Ok(None);
        };
        let equal = luminus_checker_asking::library::value(check, equal)?;
        let sides = [equation.left_type, equation.left, equation.right];
        let type_ = luminus_checker_asking::unify::applied(
            check,
            luminus_rules::Callee::Value(equal),
            &sides,
        )?
        .0;
        hypotheses.push(check.checker.rules.writing().proof_binder(type_));
    }
    Ok(Some(CaseBound { fields, hypotheses }))
}

/// What a branch of a proof by cases binds (`case_bound`).
pub struct CaseBound {
    pub fields: Vec<Local>,
    pub hypotheses: Vec<Local>,
}

/// A failure of a branch of a split, said of the goal as it was asked,
/// `asked`, with its case first among the values it fails at
/// (`decided.rs`, `counterexample`): the variable and the constructor the
/// branch refined it to, or a proposition and whether it holds. Splits
/// one inside another each add theirs, the outermost first. A
/// refutation with no case as it is.
fn in_case(
    check: &mut Checker<'_>,
    refutation: answer::Refutation,
    (name, case): (String, Option<String>),
    asked: String,
) -> Answer {
    use luminus_diagnostics::Value as Named;
    match case {
        Some(case) => {
            Answer::Fails(Failure::Refuted(refutation.said(
                check,
                |message, values| {
                    // As `decided.rs`, `shown`, writes the values.
                    let shown = format!(
                        ", where `{name}` = {case}{}",
                        values.replacen(", where ", ", ", 1)
                    );
                    let message = message
                        .replaced("values", |values| {
                            let mut record = vec![(name, Named::Text(case))];
                            if let Some(Named::Record(more)) = values {
                                record.extend(more);
                            }
                            Named::Record(record)
                        })
                        .replaced("goal", |_| Named::Text(asked));
                    (message, shown)
                },
            )))
        }
        None => Answer::Fails(Failure::Refuted(refutation)),
    }
}

/// The goal decided by cases on the decision of a proposition, an
/// equation of two numbers (`language/proofs.md`, Two procedures) or the
/// condition of a rule (`conditional.rs`): `.Yes(h)` with `h` among the
/// hypotheses, `.No(n)` with `n`, each branch asked of the driver again;
/// the term is the `match` on the decision, written as a function of it
/// applied to it, as `disjunction.rs` writes one. Theory combination
/// splits so a disjunction of equalities the integers imply with no one
/// of them implied (Bozzano et al., "Efficient theory combination via
/// boolean search", Information and Computation 204(10), 2006). None
/// where the proposition was split on already on this path, or has no
/// decision.
fn split_decision(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    when: When,
    base: Within,
    proposition: Value,
    head: &mut Option<answer::Refutation>,
) -> Stopping<Option<Answer>> {
    for &before in &base.decided {
        if check
            .asking()
            .converts_where_it_stands(before, proposition)?
        {
            return Ok(None);
        }
    }
    let Some((decision, decision_type)) =
        crate::decisions::decision_value(check, goal.at(), proposition)?
    else {
        return Ok(None);
    };
    let variable = check.checker.rules.writing().proof_binder(decision_type);
    let environment = check.checker.rules.writer().environment_now();
    let mut branches = Vec::with_capacity(2);
    for form in DecisionForm::ALL {
        let number = form.number();
        if !spent(check, goal)? {
            return Ok(Some(Answer::Fails(Failure::Stopped(Budget::Splits))));
        }
        let asked = (decision_type, Value::Local(variable), number, environment);
        let Some(probed) = luminus_rules::Typing::probing(check, asked, |check, probe| {
            let bound = match case_bound(&mut check.asking(), probe)? {
                Some(bound) if bound.fields.len() == 1 && bound.hypotheses.is_empty() => bound,
                _ => return Ok(None),
            };
            let field = bound.fields[0];
            let mut hypotheses = base.hypotheses.clone();
            hypotheses.push((Value::Local(field), check.checker.rules.local_type(field)));
            let mut decided = base.decided.clone();
            decided.push(proposition);
            let within = Within {
                hypotheses,
                made: base.made.clone(),
                taken: base.taken.clone(),
                bounded: base.bounded,
                decided,
            };
            let answer = check.nested(|check| {
                let (at_head, decider) = driver::at_head(check, goal.type_())?;
                let branch = goal.branch(at_head, within);
                Ok::<_, luminus_checker_state::checker::Stop>(
                    driver::proved(check, &branch, decider, when)?.answer,
                )
            });
            let answer = answer.map(|answer| {
                let at_atoms = matches!(
                    &answer,
                    Answer::Fails(Failure::Refuted(refutation)) if refutation.at_atoms()
                );
                (answer.of_branch(check.checker), at_atoms)
            });
            Ok::<_, luminus_checker_state::checker::Stop>(Some((bound, answer)))
        })?
        else {
            continue;
        };
        let Some((bound, answer)) = probed? else {
            return Ok(None);
        };
        let (answer, at_atoms) = answer?;
        // The case is whether the proposition holds.
        let case = |check: &mut Searching<'_, '_>| {
            let name = luminus_checker_report::printer::printed(check.checker, proposition);
            let case = match form {
                DecisionForm::Yes => "holds",
                DecisionForm::No => "does not hold",
            }
            .to_owned();
            let asked = luminus_checker_report::printer::printed(check.checker, goal.type_());
            (name, case, asked)
        };
        match answer {
            Answer::Proved(proof) => branches.push(ProofCase {
                number,
                fields: bound.fields,
                hypotheses: bound.hypotheses,
                steps: proof.steps,
                result: proof.result,
            }),
            Answer::Fails(Failure::Refuted(refutation)) => {
                let (name, case, asked) = case(check);
                return Ok(Some(in_case(
                    check.checker,
                    refutation,
                    (name, Some(case)),
                    asked,
                )));
            }
            // A branch refuted at atoms answers nothing of its own
            // (`Answer::of_branch`): the goal fails as its head said, in
            // this case, where the head's failure names no values of
            // its own, which another reading found.
            Answer::NotMine
                if at_atoms
                    && head
                        .as_ref()
                        .is_some_and(answer::Refutation::names_no_values) =>
            {
                let (name, case, asked) = case(check);
                let Some(refutation) = head.take() else {
                    return Ok(Some(Answer::NotMine));
                };
                return Ok(Some(in_case(
                    check.checker,
                    refutation,
                    (name, Some(case)),
                    asked,
                )));
            }
            other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
                return Ok(Some(other));
            }
        }
    }
    let cases = ProofPart::Cases {
        scrutinee: variable,
        motive: Box::new(ProofPart::Value(goal.type_())),
        branches,
        over: None,
    };
    let binders = vec![(variable, ProofPart::Value(decision_type), None)];
    Ok(Some(Answer::Proved(Proof {
        steps: vec![ProofStep {
            type_: ProofPart::FunctionType {
                binders: binders.clone(),
                result: Box::new(ProofPart::Value(goal.type_())),
            },
            value: ProofPart::Function {
                kind: luminus_rules::terms::Kind::Erased,
                binders,
                body: Box::new(cases),
            },
            names: None,
        }],
        result: ProofPart::Apply(
            Box::new(ProofPart::Step(0)),
            vec![ProofPart::Value(decision)],
        ),
    })))
}

/// Whether a call is inverted (`language/proofs.md`, Decided equality,
/// Inversion): it waits on a `match` on a variable, and in every case
/// the probe of `match` leaves, it computes to a value written with a
/// constructor no other case gives. The variable and the head of each
/// case; none otherwise. A definition by `match` on one parameter whose
/// branches give distinct heads is one, and so is any call that reaches
/// such a `match`, the syntax of no body read. Agda inverts by the
/// clauses of a definition (`Agda.TypeChecking.Injectivity`); the probe
/// reads the cases as the rules compute them. O(the constructors, a
/// probe and a weak head each).
pub(crate) fn inverse(
    check: &mut Searching<'_, '_>,
    call: Value,
) -> Stopping<Option<(Local, Vec<ConstructorHead>)>> {
    let Some((variable, type_, count)) = waited_variable(&mut check.asking(), call)? else {
        return Ok(None);
    };
    let environment = check.checker.rules.writer().environment_now();
    let mut heads: Vec<ConstructorHead> = Vec::with_capacity(count);
    for number in luminus_rules::terms::ConstructorNumber::each(count) {
        let asked = (type_, Value::Local(variable), number, environment);
        let Some(head) = luminus_rules::Typing::probing(check, asked, |check, _| {
            constructor_head(&mut check.asking(), call)
        })?
        else {
            continue;
        };
        match head? {
            Some(head) if !heads.contains(&head) => heads.push(head),
            _ => return Ok(None),
        }
    }
    Ok(Some((variable, heads)))
}

/// A goal that waits on a `match` on a value `e` that is no variable: `e`
/// taken over by a new variable, with its equation and the hypotheses
/// and the goal that read it read over the variable, then the variable
/// split. None where nothing reads `e` but `e`, which no split reduces.
/// O(the hypotheses), and the split.
fn generalized(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    when: When,
    base: Within,
    (scrutinee, through, type_, count, former): (Value, Through<'_>, Value, usize, Former),
) -> Stopping<Option<Answer>> {
    let Some(equal) = check.checker.members.offered(Role::Equal) else {
        return Ok(None);
    };
    let equal = equal.target(check.checker);
    let variable = check.checker.rules.writing().proof_binder(type_);
    let equation_type = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(equal),
        &[type_, scrutinee, Value::Local(variable)],
    )?
    .0;
    let equation = check.checker.rules.writing().proof_binder(equation_type);
    let mut binders = Vec::new();
    let mut arguments = Vec::new();
    let mut inside = Vec::with_capacity(base.hypotheses.len() + 1);
    // A binder the goal opened that the scrutinee was found in is read at
    // the weak heads it was found through; any other value as it is
    // written. A fact of the scope read so, as `Filled(q)`, would be split
    // at what its definition unfolds to, without end.
    let opened: Vec<Value> = goal.parameters().map(|&(_, type_, _)| type_).collect();
    let through_of = |type_: Value| match through {
        Some((root, through)) if root == type_ && opened.contains(&type_) => through,
        Some(_) | None => &[],
    };
    // The variables the search made are no names of the scope: a type
    // read over the variable may read them where the scrutinee is not,
    // as the hypothesis of a default branch reads a binder of the goal
    // the scrutinee was found under, and they are written as what they
    // are.
    let unnamed = goal.opened_variables();
    for &(proof, type_) in &base.hypotheses {
        match check
            .checker
            .rules
            .writing()
            .over_variable(type_, scrutinee, variable, through_of(type_), &unnamed)
            .refused_as_none()?
            .flatten()
        {
            Some(over) => {
                let binder = check.checker.rules.writing().proof_binder(over);
                binders.push((binder, ProofPart::Value(over), None));
                arguments.push(ProofPart::Value(proof));
                inside.push((Value::Local(binder), over));
            }
            // A hypothesis that cannot be written over the variable is
            // not taken over.
            None => inside.push((proof, type_)),
        }
    }
    let motive = check
        .checker
        .rules
        .writing()
        .over_variable(goal.type_(), scrutinee, variable, &[], &unnamed)
        .refused_as_none()?
        .flatten()
        .unwrap_or(goal.type_());
    // A split that takes nothing over reduces nothing.
    if binders.is_empty() && motive == goal.type_() {
        return Ok(None);
    }
    inside.push((Value::Local(equation), equation_type));
    let mut taken = base.taken;
    taken.push(scrutinee);
    let within = Within {
        hypotheses: inside,
        made: base.made,
        taken,
        bounded: base.bounded,
        decided: base.decided,
    };
    let split = Split {
        variable,
        type_,
        count,
        former,
        ancestry: Rc::from([]),
    };
    let cases = match split_variable(check, goal, when, motive, within, split)? {
        Answer::Proved(proof) => proof,
        other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => return Ok(Some(other)),
    };
    let reflexive = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(equal),
        &[type_, scrutinee, scrutinee],
    )?
    .0;
    let reflexivity = luminus_checker_asking::unify::constructor_fields(
        &mut check.asking(),
        reflexive,
        ConstructorNumber::ONLY,
        &[],
    )?
    .and_then(|at| at.value)
    .ok_or(luminus_rules::Wrong::malformed())?;
    // A value of another type than the variable, an array taken over by
    // the list of its cells, is no scrutinee of the rule of a `match`:
    // the proof is the function of the variable, its equation and the
    // hypotheses, called on the value, `.Reflexivity` and their proofs.
    let own_type = match check.typing().type_of_value(scrutinee)? {
        Some(of) => check.asking().converts_where_it_stands(of, type_)?,
        None => true,
    };
    if !own_type {
        let mut all = vec![
            (variable, ProofPart::Value(type_), None),
            (equation, ProofPart::Value(equation_type), None),
        ];
        all.append(&mut binders);
        let mut given = vec![ProofPart::Value(scrutinee), ProofPart::Value(reflexivity)];
        given.append(&mut arguments);
        let function_type = ProofPart::FunctionType {
            binders: all.clone(),
            result: Box::new(ProofPart::Value(motive)),
        };
        let function = ProofPart::Function {
            kind: luminus_rules::terms::Kind::Erased,
            binders: all,
            body: Box::new(cases.result),
        };
        return Ok(Some(Answer::Proved(Proof {
            steps: vec![ProofStep {
                type_: function_type,
                value: function,
                names: None,
            }],
            result: ProofPart::Apply(Box::new(ProofPart::Step(0)), given),
        })));
    }
    let Proof {
        steps,
        result:
            ProofPart::Cases {
                scrutinee: taken,
                motive,
                branches,
                over: None,
            },
    } = cases
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    // The `match` on the value itself, so that the proof is written back
    // as it was checked (`TakenOver`): the variable and its equation are
    // the rule's own in each branch, and the hypotheses taken over are
    // binders of its motive.
    let over = luminus_rules::TakenOver {
        value: scrutinee,
        equation,
        binders,
        arguments,
        reflexivity,
    };
    Ok(Some(Answer::Proved(Proof {
        steps,
        result: ProofPart::Cases {
            scrutinee: taken,
            motive,
            branches,
            over: Some(Box::new(over)),
        },
    })))
}
