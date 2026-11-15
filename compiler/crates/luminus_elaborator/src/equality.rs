//! Decided equality (`language/proofs.md`, Decided equality): a goal
//! `Equal(a, b)` at any type, `Empty`, or a function type to one of those
//! as `Not(Equal(a, b))`, decided by the congruence closure of the `Equal`
//! hypotheses in scope (`luminus_decide`, `closure.rs`), and its
//! explanation written as the proof.
//!
//! **The reading.** Each side of the goal and of each hypothesis is
//! brought to its normal form by computation, one level at a time, and
//! interned as nodes of the closure: a call of a member, stuck, or a
//! member that never unfolds at its arguments, is its head applied to the
//! nodes of its arguments; any other value is a leaf, one leaf for values
//! that convert. What congruence does at each argument of a head is read
//! off its type once: a binder a later type or the result reads is fixed,
//! a proposition is skipped, the others are compared, numbers among them.
//! A constructor states its type and its number, and takes apart each
//! field whose type reads no other field; `.Class` of a quotient takes
//! none apart. Only the searcher reads this way: the kernel types the
//! proof, and reads no closure.
//!
//! **Numbers.** Where two calls would be one but for two numbers, the
//! arithmetic is asked of the two, quietly, with the hypotheses in scope
//! (`decided.rs`), and an equation it decides is given back to the
//! closure, until none is new.
//!
//! The hypotheses are the equations, the differences and the constructors
//! a default branch excludes in scope, a record of them by its fields. A
//! value of a record is read as its constructor at its fields, the
//! positions of a head are read off its type at its own mention, a tuple
//! is a constructor of one case, and a field of a value that waits is the
//! head of that field.
//!
//! **The proof** is a sequence of statements, one for each step of the
//! explanation, written by the kernel (`luminus_kernel`, `proof.rs`): a
//! hypothesis is its proof, `symmetry` and `transitivity` are calls of the
//! lemmas, a congruence is `congruence` over the function of one
//! argument that differs, in turn where several do, and a field of an
//! equation of two constructors is that field of its proof. A
//! contradiction is the `match` with no branch on a proof of `Empty`: an
//! equation of two constructors of one type, a difference applied to the
//! proof of its sides, or the equation of a node with a term built over it
//! under constructors, refuted inside a function of that node, where it
//! is a variable, as the kernel's unification refutes a cycle.
//! The proof is a term and not a certificate of steps checked by
//! lookups (Z3's proof DAG): injectivity and disjointness are already
//! the rows of `Equal` at constructors, so a checker of steps would
//! state them a second time. Each step is named once and mentioned
//! after, so a step two paths reach is written once.
//! A goal of the arithmetic that is none of these is decided here only
//! where the equations alone contradict each other (`contradicted`): the
//! `match` with no branch at that goal.
//!
//! **A refutation that waits on a `match`.** A refutation not found that
//! waits on a `match` on a variable of a `type` with no index is searched
//! again under each constructor (`Check::probe`), its proof the `match` on
//! the variable (`by_cases`, a limit of splits that only refuses). One
//! that waits on a `match` on another value takes the value over by a new
//! variable, with its equation and the hypotheses that read it over the
//! variable (`generalized`, `Check::over_variable`), then splits the
//! variable. LUS3002 where the goal is not proved.
//!
//! **Not written yet: a `congruence` for a move of the search.** A
//! `congruence` written for a hole or a request must name nothing of the
//! scope that a lambda does not capture: the values it would name are
//! passed first in a tuple, `function (held: H, x: A(held)) { .. }`, by
//! `congruence_with` of the prelude. A value is a variable with its fields
//! taken, and the tuple also takes each value whose type names one it
//! takes. It is erased.
//!
//! Time: the reading of the goal and of the hypotheses that are
//! equations or differences, each value once a level; the closure; and
//! the proof, O(its steps), each a quote of the values it names. Space:
//! the nodes.

use std::collections::HashMap;

use luminus_decide::closure::{
    By, Closed, Closure, Conflict, Constructor, Head, HeadForm, Node, Position, Step,
};
use luminus_diagnostics::{Code, Message};
use luminus_kernel::{
    Budget, EliminationShape, Escape, HeadShape, Local, Numeric, ProofCase, ProofPart as Part,
    ProofStep, Refusal, Shape, Value,
};
use luminus_terms::{Member, Read as _, Target as Import, Unknown};

use crate::decided::{Asked, Decided};
use crate::elaboration::{Ck, Elab};
use crate::names::At;
use crate::roles::Role;

/// The form of a goal: an equation, `Empty`, or any other goal, which
/// only a contradiction of the equations decides: two constructors that
/// meet, or a value its own part (`language/proofs.md`, Constructors).
#[derive(Clone, Copy)]
enum Goal {
    Equal {
        of: Value<Unknown>,
        left: Value<Unknown>,
        right: Value<Unknown>,
    },
    Empty,
    Absurd(Value<Unknown>),
}

/// A goal opened: the binders of a goal of function type, each a new
/// variable with its type, and what it is to prove.
struct Opened {
    parameters: Vec<(Local<Unknown>, Value<Unknown>)>,
    goal: Goal,
}

/// A node with the value it was read from and its type, and for a call
/// the type of its head as its mention reads it.
struct Read {
    value: Value<Unknown>,
    type_: Value<Unknown>,
    callee: Option<Value<Unknown>>,
}

/// What a head is beside its form: what it calls, how many of its
/// arguments are parameters of a constructor, and for each argument the
/// later ones of a proposition whose types read it.
struct Callee {
    kind: Calls,
    parameters: usize,
    dependents: Vec<Vec<usize>>,
}

/// What a head calls.
#[derive(Clone, Copy)]
enum Calls {
    /// A member, at its arguments.
    Member(Import),
    /// The tuple of its arguments.
    Tuple,
    /// The field of that number of its one argument.
    Field(u32),
}

/// An equation or a difference given to the closure: its proof and its
/// type.
#[derive(Clone, Copy)]
struct Given {
    proof: Value<Unknown>,
    type_: Value<Unknown>,
}

/// The lemmas a proof is written with, each a mention.
struct Lemmas {
    equal: Import,
    symmetry: Value<Unknown>,
    transitivity: Value<Unknown>,
    congruence: Value<Unknown>,
    empty: Value<Unknown>,
}

/// The values read into nodes.
struct Reader {
    closure: Closure,
    nodes: Vec<Read>,
    heads: HashMap<(usize, Member), Option<Head>>,
    callees: Vec<Callee>,
    locals: HashMap<Local<Unknown>, Node>,
    /// The leaves that are no variable, told apart by conversion.
    others: Vec<Node>,
    /// The heads of tuples and of fields made, each with the type it reads,
    /// told apart by conversion.
    tuples: Vec<(Value<Unknown>, Head)>,
    fields: Vec<(u32, Value<Unknown>, Head)>,
    /// The records being read as their constructor, so that one which
    /// reaches itself through its fields is read once.
    expanding: Vec<(usize, Member)>,
    /// The node of each value read plain or not, with the type it was
    /// read at, where no record was being expanded: a value two places
    /// share, as both operands of `self(w1) + self(w1)`, is read once.
    interned: HashMap<(Value<Unknown>, bool), (Value<Unknown>, Node)>,
    /// Each former whose constructors were met, numbered.
    formers: HashMap<(usize, Member), u32>,
    quotient: Option<(usize, Member)>,
    /// The proof and the type of each equation given, by its place.
    equations: Vec<Given>,
    /// The proof and the type of each difference given, by its place.
    differences: Vec<Given>,
    /// The proof and the type of each exclusion given, by its place.
    exclusions: Vec<Given>,
    /// Whether only the equations are given: a difference or an
    /// exclusion decides no goal of `Goal::Absurd`.
    equations_only: bool,
}

/// Decides a goal the arithmetic does not, where it is a goal of decided
/// equality, from the hypotheses: `Filled` where the closure proves it;
/// otherwise as `asked` says, an error being LUS3002 where `report`.
/// None where the goal is none of decided equality.
pub(crate) fn decided(
    check: &mut Ck<'_>,
    own: &crate::unify::Own,
    goal: Value<Unknown>,
    at: At,
    asked: Asked,
    kept: Option<&[(Value<Unknown>, Value<Unknown>)]>,
    report: bool,
) -> Elab<Option<Decided>> {
    if check.run().closing || check.holds_unknown(goal)? {
        return Ok(None);
    }
    let Some(opened) = opened(check, goal)? else {
        return Ok(None);
    };
    decided_as(check, own, &opened, (at, asked), kept, report)
}

/// Decides a goal of arithmetic, or any goal that is none of decided
/// equality, where the equations in scope contradict each other: two
/// constructors that meet or a value its own part decide every goal
/// (`language/proofs.md`, Constructors). A difference whose sides meet
/// decides no such goal: the program brings its `Empty` in. `Filled`
/// where it is decided, none otherwise.
pub(crate) fn contradicted(
    check: &mut Ck<'_>,
    own: &crate::unify::Own,
    goal: Value<Unknown>,
    (at, asked): (At, Asked),
    kept: Option<&[(Value<Unknown>, Value<Unknown>)]>,
) -> Elab<Option<Decided>> {
    if check.run().closing || check.holds_unknown(goal)? {
        return Ok(None);
    }
    let opened = Opened {
        parameters: Vec::new(),
        goal: Goal::Absurd(goal),
    };
    decided_as(check, own, &opened, (at, asked), kept, false)
}

/// Decides a goal opened, as `decided` says.
fn decided_as(
    check: &mut Ck<'_>,
    own: &crate::unify::Own,
    opened: &Opened,
    (at, asked): (At, Asked),
    kept: Option<&[(Value<Unknown>, Value<Unknown>)]>,
    report: bool,
) -> Elab<Option<Decided>> {
    let unknown = own.unknown();
    let Some(lemmas) = lemmas(check)? else {
        return Ok(None);
    };
    let mut hypotheses = match kept {
        Some(kept) => kept.to_vec(),
        None => crate::unify::hypotheses_in_scope(check, own)?,
    };
    // The steps of the contents the goal and the equations read, as
    // equations of their own.
    let mut sides = Vec::new();
    if let Goal::Equal { left, right, .. } = opened.goal {
        sides.extend([left, right]);
    }
    for &(_, type_) in &hypotheses {
        if let Some([_, left, right]) = check.equal_sides(type_)? {
            sides.extend([left, right]);
        }
    }
    let steps = check.nested(|check| crate::contents::content_steps(check, &sides, at))?;
    hypotheses.extend(steps);
    let hypotheses = hypotheses.as_slice();
    match proved(check, &lemmas, unknown, opened, hypotheses)? {
        Outcome::Proved => Ok(Some(Decided::Filled)),
        Outcome::Occurs => {
            // A hypothesis whose proof holds the hole would make the term
            // hold itself: set aside, and decided again.
            let mut kept = Vec::with_capacity(hypotheses.len());
            for &(proof, type_) in hypotheses {
                if !check.unknowns_held(proof)?.contains(&unknown) {
                    kept.push((proof, type_));
                }
            }
            match proved(check, &lemmas, unknown, opened, &kept)? {
                Outcome::Proved => Ok(Some(Decided::Filled)),
                _ => Ok(Some(Decided::NotAGoal)),
            }
        }
        // Where another stage answers after this one, it is told the
        // budget stopped this one, so that its failure is no answer.
        Outcome::Stopped(budget) if asked == Asked::Quietly || !report => {
            Ok(Some(Decided::Stopped(budget)))
        }
        Outcome::Stopped(budget) if report => Err(check.run_mut().error(
            Code::BudgetPassed,
            at,
            crate::elaboration::passed("the closure of the equations for this goal", budget),
        )),
        Outcome::Unproved(_) if asked == Asked::Quietly => Ok(Some(Decided::Fails(String::new()))),
        Outcome::Unproved(_)
            if report
                && asked == Asked::Waiting
                && crate::decided::waits(check, own, hypotheses, at)? =>
        {
            Ok(Some(Decided::NotAGoal))
        }
        Outcome::Unproved(place) if report => {
            let message = match opened.goal {
                Goal::Equal { left, right, .. } => {
                    let left = crate::printer::printed(check, left);
                    let right = crate::printer::printed(check, right);
                    Message::new(
                        "`{left}` and `{right}` are not proved equal by the equations in scope: they differ {place}",
                    )
                    .with("left", luminus_diagnostics::Value::Text(left))
                    .with("right", luminus_diagnostics::Value::Text(right))
                    .with("place", luminus_diagnostics::Value::Text(place))
                }
                Goal::Empty | Goal::Absurd(_) => {
                    Message::new("the hypotheses in scope do not contradict each other")
                }
            };
            Err(crate::decided::fails(
                check,
                own,
                Code::EqualityHoleFails,
                at,
                message,
            ))
        }
        Outcome::Stopped(_) | Outcome::Unproved(_) => Ok(None),
    }
}

/// The hypotheses the checker makes of the atoms of a reading by the
/// closure of the equations in scope (`language/proofs.md`, Hypotheses
/// the checker makes, group 2), each a proof and its type: of the atoms
/// of one class, that each is the first; of an atom whose class holds a
/// closed number, that it is that number; of a call whose arguments
/// the closure proves equal to closed values, that it is the number the
/// call on those computes to; and of a product, a quotient or a
/// remainder the reading read (`calls`), with an operand the closure
/// proves equal to a closed number, that it is the call with that number
/// in its place.
/// Each proof is a hole the closure solves. `atoms` holds each atom with
/// whether it is of the `Integer`.
pub(crate) fn of_atoms(
    check: &mut Ck<'_>,
    (atoms, calls): ReadAtoms<'_>,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
) -> Elab<Vec<(Value<Unknown>, Value<Unknown>)>> {
    if (atoms.is_empty() && calls.is_empty()) || check.run().closing {
        return Ok(Vec::new());
    }
    let mut equations = Vec::new();
    for &(proof, type_) in hypotheses {
        if !check.holds_unknown(type_)? && check.equal_sides(type_)?.is_some() {
            equations.push((proof, type_));
        }
    }
    if equations.is_empty() {
        return Ok(Vec::new());
    }
    let Some(lemmas) = lemmas(check)? else {
        return Ok(Vec::new());
    };
    let mut types = [None, None];
    for (at, name) in [Role::Natural, Role::Integer].into_iter().enumerate() {
        if let Some((block, member)) = check.run_mut().role(name) {
            let import = check.run_mut().import(block, member);
            types[at] = Some(check.member_applied(import, &[])?.0);
        }
    }
    let mut reader = new_reader(check);
    let mut nodes = Vec::with_capacity(atoms.len());
    for &(atom, integer) in atoms {
        let Some(type_) = types[usize::from(integer)] else {
            return Ok(Vec::new());
        };
        nodes.push(intern(check, &mut reader, atom, type_)?);
    }
    // The products, quotients and remainders read, each of its type.
    let mut read_calls = Vec::with_capacity(calls.len());
    for &call in calls {
        if let Some(type_) = check.type_of_waiting(call)? {
            let node = intern(check, &mut reader, call, type_)?;
            if !read_calls.contains(&node) {
                read_calls.push(node);
            }
        }
    }
    for (proof, type_) in equations {
        given(check, &mut reader, proof, type_)?;
    }
    if !matches!(
        reader.closure.close(check.limits().merges),
        Closed::Consistent
    ) {
        return Ok(Vec::new());
    }
    // The pairs to state: of each atom, the first atom of its class, or a
    // closed number of it.
    let mut stated: Vec<(Node, Node)> = Vec::new();
    for (at, &node) in nodes.iter().enumerate() {
        let first = nodes[..at]
            .iter()
            .copied()
            .find(|&before| reader.closure.equal(before, node));
        match first {
            Some(first) if first != node => stated.push((first, node)),
            Some(_) => {}
            None => {
                if let Some(closed) = closed_in_class(check, &reader, node)?
                    && closed != node
                {
                    stated.push((node, closed));
                }
            }
        }
    }
    let mut made = Vec::with_capacity(stated.len());
    for (left, right) in stated {
        if let Some(proof) = stated_equal(check, &reader, &lemmas, left, right)? {
            made.push(proof);
        }
    }
    // A call whose arguments the closure proves equal to closed values,
    // where the call on those computes to a number.
    for &node in &nodes {
        if closed_in_class(check, &reader, node)?.is_some() {
            continue;
        }
        if let Some(proof) = on_closed(check, &mut reader, &lemmas, node, true)? {
            made.push(proof);
        }
    }
    // Last, a product, a quotient or a remainder with an operand the
    // closure proves equal to a closed number: the call with that number
    // in its place, which the reading reads by a literal.
    for &node in &read_calls {
        if let Some(proof) = on_closed(check, &mut reader, &lemmas, node, false)? {
            made.push(proof);
        }
    }
    Ok(made)
}

/// The atoms of a reading, each with whether it is of the `Integer`, and
/// the products, quotients and remainders it read.
pub(crate) type ReadAtoms<'a> = (&'a [(Value<Unknown>, bool)], &'a [Value<Unknown>]);

/// A reader with nothing read.
fn new_reader(check: &mut Ck<'_>) -> Reader {
    let quotient = check
        .run_mut()
        .role(Role::Quotient)
        .map(|(block, member)| (std::sync::Arc::as_ptr(block) as usize, member));
    Reader {
        closure: Closure::new(),
        nodes: Vec::new(),
        heads: HashMap::new(),
        callees: Vec::new(),
        locals: HashMap::new(),
        others: Vec::new(),
        tuples: Vec::new(),
        fields: Vec::new(),
        expanding: Vec::new(),
        interned: HashMap::new(),
        formers: HashMap::new(),
        quotient,
        equations: Vec::new(),
        differences: Vec::new(),
        exclusions: Vec::new(),
        equations_only: false,
    }
}

/// A node of the class of a node that is a closed value: a number, or a
/// constructor whose fields are closed. O(the class and what its
/// constructors hold).
fn closed_in_class(check: &mut Ck<'_>, reader: &Reader, node: Node) -> Elab<Option<Node>> {
    for &member in reader.closure.class_of(node) {
        if closed(check, reader, member)? {
            return Ok(Some(member));
        }
    }
    Ok(None)
}

/// Whether a node is a closed value: a number written in binary, or a
/// constructor at closed fields.
fn closed(check: &mut Ck<'_>, reader: &Reader, node: Node) -> Elab<bool> {
    let mut work = vec![node];
    while let Some(at) = work.pop() {
        match reader.closure.applied(at) {
            None => {
                let value = reader.nodes[at.0 as usize].value;
                if !matches!(check.shape(value)?.0, Shape::Literal(_)) {
                    return Ok(false);
                }
            }
            Some((head, arguments)) => {
                let Some(constructor) = &reader.closure.head_form(head).constructor else {
                    return Ok(false);
                };
                for (position, &argument) in arguments.iter().enumerate() {
                    if constructor.fields[position] {
                        work.push(argument);
                    }
                }
            }
        }
    }
    Ok(true)
}

/// The proof of an equation of two nodes of one class, a hole the closure
/// solves, with its type: none where the hole is not solved.
fn stated_equal(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    left: Node,
    right: Node,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let type_ = equation_of(check, reader, lemmas, left, right)?;
    let mut writing = Writing {
        steps: Vec::new(),
        placed: HashMap::new(),
    };
    let place = proof_of(check, reader, lemmas, &mut writing, left, right)?;
    solved_hole(check, type_, &writing, place)
}

/// A hole of a type solved by the steps written, the last at `place`:
/// its value and its type, or none where the rules refuse the proof.
fn solved_hole(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
    writing: &Writing,
    place: usize,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let (hole, typed) = check.hole_of(type_)?;
    match check.solve_proof(hole, &[], &writing.steps, &Part::Step(place)) {
        Ok(Ok(())) => Ok(Some((check.value(&typed)?, type_))),
        Ok(Err(_)) | Err(_) => {
            check.run_mut().unknowns.entry_mut(hole).dead = true;
            Ok(None)
        }
    }
}

/// Where a call has compared arguments the closure proves equal to
/// closed values: the proof that it is the call on those, a congruence,
/// and its type. Where `computes`, only where the call on those computes
/// to a number, which the type of the hole reads by computation.
fn on_closed(
    check: &mut Ck<'_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    node: Node,
    computes: bool,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let Some((head, arguments)) = reader.closure.applied(node) else {
        return Ok(None);
    };
    let arguments = arguments.to_vec();
    let positions = reader.closure.head_form(head).positions.clone();
    let mut replaced = Vec::new();
    for (position, &argument) in arguments.iter().enumerate() {
        if !matches!(positions[position], Position::Compared { .. }) {
            continue;
        }
        if let Some(closed) = closed_in_class(check, reader, argument)?
            && closed != argument
        {
            replaced.push((position, argument, closed));
        }
    }
    if replaced.is_empty() {
        return Ok(None);
    }
    let value_of = |reader: &Reader, at: Node| reader.nodes[at.0 as usize].value;
    let left_values: Vec<Value<Unknown>> =
        arguments.iter().map(|&at| value_of(reader, at)).collect();
    let mut right_values = left_values.clone();
    for &(position, _, closed) in &replaced {
        right_values[position] = value_of(reader, closed);
    }
    let Calls::Member(import) = reader.callees[head.0 as usize].kind else {
        return Ok(None);
    };
    let on_closed = check.member_applied(import, &right_values)?.0;
    let of = reader.nodes[node.0 as usize].type_;
    let number = match computes {
        true => {
            let computed_node = intern(check, reader, on_closed, of)?;
            if !closed(check, reader, computed_node)? {
                return Ok(None);
            }
            reader.nodes[computed_node.0 as usize].value
        }
        false => on_closed,
    };
    let read = &reader.nodes[node.0 as usize];
    let (of, atom) = (read.type_, read.value);
    let Some(callee) = read.callee else {
        return Ok(None);
    };
    let mut writing = Writing {
        steps: Vec::new(),
        placed: HashMap::new(),
    };
    let mut proofs = Vec::with_capacity(replaced.len());
    for &(position, argument, closed) in &replaced {
        let place = proof_of(check, reader, lemmas, &mut writing, argument, closed)?;
        proofs.push((position as u32, place));
    }
    let called = Called {
        import,
        callee,
        result: of,
    };
    let place = congruence_over(
        check,
        lemmas,
        &mut writing,
        &called,
        (left_values, atom),
        (&right_values, on_closed),
        &proofs,
    )?;
    let type_ = check.member_applied(lemmas.equal, &[of, atom, number])?.0;
    solved_hole(check, type_, &writing, place)
}

/// What the closure did with a goal.
enum Outcome {
    Proved,
    /// The proof would hold the hole itself.
    Occurs,
    /// This budget was spent: nothing is known.
    Stopped(Budget),
    /// Not proved: where the two sides differ, as a message says it.
    Unproved(String),
}

/// The lemmas of the library a proof is written with; none where the
/// library has them not.
fn lemmas(check: &mut Ck<'_>) -> Elab<Option<Lemmas>> {
    let mention = |check: &mut Ck<'_>, name: Role| -> Elab<Option<(Import, Value<Unknown>)>> {
        let Some((block, member)) = check.run_mut().role(name) else {
            return Ok(None);
        };
        let import = check.run_mut().import(block, member);
        Ok(Some((import, check.member_applied(import, &[])?.0)))
    };
    let (
        Some((equal, _)),
        Some((_, symmetry)),
        Some((_, transitivity)),
        Some((_, congruence)),
        Some((_, empty)),
    ) = (
        mention(check, Role::Equal)?,
        mention(check, Role::Symmetry)?,
        mention(check, Role::Transitivity)?,
        mention(check, Role::Congruence)?,
        mention(check, Role::Empty)?,
    )
    else {
        return Ok(None);
    };
    Ok(Some(Lemmas {
        equal,
        symmetry,
        transitivity,
        congruence,
        empty,
    }))
}

/// A goal as decided equality reads it: under the binders of a function
/// type, an `Equal` or `Empty`. None for any other.
fn opened(check: &mut Ck<'_>, goal: Value<Unknown>) -> Elab<Option<Opened>> {
    let mut parameters = Vec::new();
    let mut at = goal;
    if let Value::FunctionType(_) = check.weak_head(at)? {
        let mut telescope = check.telescope(at)?;
        for _ in 0..telescope.count() {
            let type_ = check.parameter(&telescope)?;
            let local = check.proof_binder(type_);
            check.give(&mut telescope, Value::Local(local))?;
            parameters.push((local, type_));
        }
        at = check.result(&telescope)?;
    }
    if let Some([of, left, right]) = check.equal_sides(at)? {
        return Ok(Some(Opened {
            parameters,
            goal: Goal::Equal { of, left, right },
        }));
    }
    if is_member(check, at, Role::Empty)? {
        return Ok(Some(Opened {
            parameters,
            goal: Goal::Empty,
        }));
    }
    Ok(None)
}

/// Whether a value is a member of the library, unapplied.
fn is_member(check: &mut Ck<'_>, value: Value<Unknown>, name: Role) -> Elab<bool> {
    let Some((block, member)) = check.run_mut().role(name) else {
        return Ok(false);
    };
    let weak = check.weak_head(value)?;
    let (Shape::Rigid(mentioned, None), _) = check.shape(weak)? else {
        return Ok(false);
    };
    Ok(mentioned.member == member
        && mentioned
            .block
            .is_some_and(|of| std::sync::Arc::ptr_eq(of, block)))
}

/// The closure of the hypotheses and the goal, and the proof it finds,
/// which solves the hole.
fn proved(
    check: &mut Ck<'_>,
    lemmas: &Lemmas,
    unknown: Unknown,
    opened: &Opened,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
) -> Elab<Outcome> {
    let mut splits = check.limits().splits;
    let (steps, result) = match search(check, lemmas, opened, hypotheses, &mut splits)? {
        Searched::Found(steps, result) => (steps, result),
        Searched::Stopped(budget) => return Ok(Outcome::Stopped(budget)),
        Searched::Unproved(place) => {
            // A value in scope that can never be built is a contradiction
            // of its own, which the closure does not read.
            let motive = match opened.goal {
                Goal::Empty => Some(lemmas.empty),
                Goal::Absurd(goal) => Some(goal),
                Goal::Equal { .. } => None,
            };
            match motive
                .map(|motive| refuted_by_scope(check, motive))
                .transpose()?
            {
                Some(Some(refutation)) => (Vec::new(), refutation),
                _ => return Ok(Outcome::Unproved(place)),
            }
        }
    };
    match check.solve_proof(unknown, &opened.parameters, &steps, &result) {
        Ok(Ok(())) => Ok(Outcome::Proved),
        Ok(Err(Escape::Occurs)) => Ok(Outcome::Occurs),
        Ok(Err(_)) => Ok(Outcome::Unproved(String::new())),
        Err(Refusal::Stuck(_)) => Ok(Outcome::Unproved(String::new())),
        Err(Refusal::Wrong(wrong)) => {
            // The rules refuse a proof the closure wrote: a fault of the
            // compiler, said where the hole stands.
            Err(crate::elaboration::Stop::Refusal(Refusal::Wrong(wrong)))
        }
    }
}

/// What a search found.
enum Searched {
    /// The proof: its steps and its value.
    Found(Vec<ProofStep>, Part),
    /// This budget was spent: nothing is known.
    Stopped(Budget),
    /// Not proved: where the two sides differ, as a message says it.
    Unproved(String),
}

/// The closure of the hypotheses and the goal, and the proof it finds; a
/// refutation it does not find, by cases (`by_cases`).
fn search(
    check: &mut Ck<'_>,
    lemmas: &Lemmas,
    opened: &Opened,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
    splits: &mut u32,
) -> Elab<Searched> {
    let mut reader = new_reader(check);
    reader.equations_only = matches!(opened.goal, Goal::Absurd(_));
    let goal = match opened.goal {
        Goal::Equal { of, left, right } => {
            let left = intern(check, &mut reader, left, of)?;
            let right = intern(check, &mut reader, right, of)?;
            Some((left, right))
        }
        Goal::Empty | Goal::Absurd(_) => None,
    };
    let parameters = opened
        .parameters
        .iter()
        .map(|&(local, type_)| (Value::Local(local), type_));
    for (proof, type_) in hypotheses.iter().copied().chain(parameters) {
        given(check, &mut reader, proof, type_)?;
    }
    // The closure, and the numbers asked of the arithmetic, until none is
    // new.
    let mut tried: Vec<(Node, Node)> = Vec::new();
    loop {
        match reader.closure.close(check.limits().merges) {
            Closed::Stopped => return Ok(Searched::Stopped(Budget::Merges)),
            Closed::Contradiction(_) => break,
            Closed::Consistent => {}
        }
        if let Some((left, right)) = goal
            && reader.closure.equal(left, right)
        {
            break;
        }
        let asked: Vec<(Node, Node)> = reader
            .closure
            .numbers_asked()
            .into_iter()
            .filter(|pair| !tried.contains(pair))
            .collect();
        if asked.is_empty() {
            break;
        }
        let mut new = false;
        for (left, right) in asked {
            tried.push((left, right));
            if let Some(proof) = numbers_equal(check, &reader, lemmas, hypotheses, left, right)? {
                let place = reader.closure.equation(left, right);
                debug_assert_eq!(place as usize, reader.equations.len());
                reader.equations.push(proof);
                new = true;
            }
        }
        if !new {
            break;
        }
    }
    let conflict = match reader.closure.close(check.limits().merges) {
        Closed::Contradiction(conflict) => Some(conflict),
        Closed::Stopped => return Ok(Searched::Stopped(Budget::Merges)),
        Closed::Consistent => None,
    };
    let mut writing = Writing {
        steps: Vec::new(),
        placed: HashMap::new(),
    };
    let result = match (conflict, goal) {
        (Some(conflict), _) => {
            let empty = refuted(check, &mut reader, lemmas, &mut writing, &conflict)?;
            match opened.goal {
                Goal::Empty => empty,
                Goal::Equal { of, left, right } => {
                    let motive = check.member_applied(lemmas.equal, &[of, left, right])?.0;
                    Part::NoBranch {
                        scrutinee: Box::new(empty),
                        motive: Box::new(Part::Value(motive)),
                    }
                }
                Goal::Absurd(motive) => Part::NoBranch {
                    scrutinee: Box::new(empty),
                    motive: Box::new(Part::Value(motive)),
                },
            }
        }
        (None, Some((left, right))) if left == right => {
            Part::Value(reflexivity(check, lemmas, opened)?)
        }
        (None, Some((left, right))) if reader.closure.equal(left, right) => {
            let (steps, last) = reader.closure.explain(left, right).expect("one class");
            let place = written(check, &reader, lemmas, &mut writing, &steps, last)?;
            Part::Step(place)
        }
        (None, Some((left, right))) => {
            return Ok(Searched::Unproved(differ_at(&reader, left, right)));
        }
        // A goal no contradiction decided is no refutation to split.
        (None, None) if matches!(opened.goal, Goal::Absurd(_)) => {
            return Ok(Searched::Unproved(String::new()));
        }
        (None, None) => {
            return Ok(
                by_cases(check, lemmas, opened, hypotheses, &reader, splits)?
                    .unwrap_or(Searched::Unproved(String::new())),
            );
        }
    };
    Ok(Searched::Found(writing.steps, result))
}

/// A refutation the closure does not find, where a value it read waits on
/// a `match` (`language/proofs.md`, Decided equality, Cases): split on
/// what the `match` is on, `splits` a limit that only refuses. None where
/// nothing waits so.
fn by_cases(
    check: &mut Ck<'_>,
    lemmas: &Lemmas,
    opened: &Opened,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
    reader: &Reader,
    splits: &mut u32,
) -> Elab<Option<Searched>> {
    match waited_on(check, reader)? {
        None => Ok(None),
        Some(WaitedOn::Variable(variable, type_, count)) => {
            let split = Split {
                variable,
                type_,
                count,
            };
            split_variable(check, lemmas, opened, hypotheses, split, splits).map(Some)
        }
        Some(WaitedOn::Value(scrutinee, type_, count)) => generalized(
            check,
            lemmas,
            opened,
            hypotheses,
            (scrutinee, type_, count),
            splits,
        )
        .map(Some),
    }
}

/// A variable a proof by cases takes apart, its type, and how many
/// constructors take it apart.
#[derive(Clone, Copy)]
struct Split {
    variable: Local<Unknown>,
    type_: Value<Unknown>,
    count: usize,
}

/// One branch for each constructor, the variable refined to it at new
/// fields, in which the goal and the hypotheses that wait on the variable
/// reduce, each searched again. The proof is the `match` on the variable.
/// The branches of all depths are `splits`.
fn split_variable(
    check: &mut Ck<'_>,
    lemmas: &Lemmas,
    opened: &Opened,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
    split: Split,
    splits: &mut u32,
) -> Elab<Searched> {
    let Split {
        variable,
        type_,
        count,
    } = split;
    let environment = check.run().writer.environment_now();
    let mut branches = Vec::with_capacity(count);
    for number in 0..count as u32 {
        if *splits == 0 {
            return Ok(Searched::Stopped(Budget::Splits));
        }
        *splits -= 1;
        let Some(probe) = check.probe(type_, Value::Local(variable), number, environment)? else {
            continue;
        };
        let fields: Vec<Local<Unknown>> = probe
            .fields
            .iter()
            .filter_map(|field| match field {
                Value::Local(local) => Some(*local),
                _ => None,
            })
            .collect();
        let whole = fields.len() == probe.fields.len();
        let searched = match whole {
            true => check.nested(|check| search(check, lemmas, opened, hypotheses, splits)),
            false => Ok(Searched::Unproved(String::new())),
        };
        check.unprobe(probe);
        match searched? {
            Searched::Found(steps, result) => branches.push(ProofCase {
                number,
                fields,
                steps,
                result,
            }),
            other => return Ok(other),
        }
    }
    Ok(Searched::Found(
        Vec::new(),
        Part::Cases {
            scrutinee: variable,
            motive: Box::new(Part::Value(lemmas.empty)),
            branches,
        },
    ))
}

/// A refutation that waits on a `match` on a value `e` that is no
/// variable, as a call: `e` taken over by a new variable `s`, with
/// `Equal(e, s)` and each hypothesis that reads `e` read with `s` in its
/// place, then split on `s`. The proof is `(function (s, h: Equal(e, s),
/// h1: H1(s), ..) -> Empty { match s { .. } })(e, .Reflexivity, h1, ..)`,
/// so each branch has `Equal(e, .C(fields))` and the hypotheses at the
/// constructor, where the `match` reduces. As Lean's `split` generalizes
/// the discriminant of a `match`. O(the hypotheses), and the split.
fn generalized(
    check: &mut Ck<'_>,
    lemmas: &Lemmas,
    opened: &Opened,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
    (scrutinee, type_, count): (Value<Unknown>, Value<Unknown>, usize),
    splits: &mut u32,
) -> Elab<Searched> {
    let variable = check.proof_binder(type_);
    let equation_type = check
        .member_applied(lemmas.equal, &[type_, scrutinee, Value::Local(variable)])?
        .0;
    let equation = check.proof_binder(equation_type);
    let reflexive = check
        .member_applied(lemmas.equal, &[type_, scrutinee, scrutinee])?
        .0;
    let reflexivity = check
        .constructor_fields(reflexive, 0, &[])?
        .and_then(|at| at.value)
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    let mut binders = vec![
        (variable, Part::Value(type_)),
        (equation, Part::Value(equation_type)),
    ];
    let mut arguments = vec![Part::Value(scrutinee), Part::Value(reflexivity)];
    let mut inside = Vec::with_capacity(hypotheses.len() + 1);
    let parameters = opened
        .parameters
        .iter()
        .map(|&(local, type_)| (Value::Local(local), type_));
    for (proof, type_) in hypotheses.iter().copied().chain(parameters) {
        match check.over_variable(type_, scrutinee, variable) {
            Ok(Some(over)) => {
                let binder = check.proof_binder(over);
                binders.push((binder, Part::Value(over)));
                arguments.push(Part::Value(proof));
                inside.push((Value::Local(binder), over));
            }
            Ok(None) => inside.push((proof, type_)),
            // A hypothesis that cannot be written over the variable is
            // not taken over.
            Err(_) => inside.push((proof, type_)),
        }
    }
    // A split that takes no hypothesis over reduces nothing.
    if binders.len() == 2 {
        return Ok(Searched::Unproved(String::new()));
    }
    inside.push((Value::Local(equation), equation_type));
    let within = Opened {
        parameters: Vec::new(),
        goal: Goal::Empty,
    };
    let split = Split {
        variable,
        type_,
        count,
    };
    let cases = match split_variable(check, lemmas, &within, &inside, split, splits)? {
        Searched::Found(_, cases) => cases,
        other => return Ok(other),
    };
    let function_type = Part::FunctionType {
        binders: binders.clone(),
        result: Box::new(Part::Value(lemmas.empty)),
    };
    let function = Part::Function {
        binders,
        body: Box::new(cases),
    };
    Ok(Searched::Found(
        vec![ProofStep {
            type_: function_type,
            value: function,
        }],
        Part::Apply(Box::new(Part::Step(0)), arguments),
    ))
}

/// What a proof by cases takes apart: a variable, or a value that is no
/// variable; each with its type and how many constructors take it apart.
enum WaitedOn {
    Variable(Local<Unknown>, Value<Unknown>, usize),
    Value(Value<Unknown>, Value<Unknown>, usize),
}

/// What a value read waits on by a `match`, where it is of a `type` with
/// no index (`Check::constructors_without_index`): the first variable with
/// no value, else the first other value of a type of more than one
/// constructor.
fn waited_on(check: &mut Ck<'_>, reader: &Reader) -> Elab<Option<WaitedOn>> {
    let mut other = None;
    for read in &reader.nodes {
        let Value::Neutral(neutral) = check.weak_head(read.value)? else {
            continue;
        };
        let shape = check.neutral(neutral);
        let Some(EliminationShape::Match(_)) = shape.elimination else {
            continue;
        };
        if let (None, HeadShape::Local(local)) = (shape.of, shape.head)
            && check.local_value(local).is_none()
        {
            let type_ = check.local_type(local);
            if let Some(count) = check.constructors_without_index(type_)? {
                return Ok(Some(WaitedOn::Variable(local, type_, count)));
            }
            continue;
        }
        if other.is_some() {
            continue;
        }
        let scrutinee = match (shape.of, shape.head) {
            (Some(of), _) => Value::Neutral(of),
            (None, HeadShape::Local(local)) => Value::Local(local),
            (None, HeadShape::Member(given)) => given,
            _ => continue,
        };
        if let Some(type_) = check.type_of_waiting(scrutinee)?
            && let Some(count) = check.constructors_without_index(type_)?
            && count > 1
        {
            other = Some(WaitedOn::Value(scrutinee, type_, count));
        }
    }
    Ok(other)
}

/// The proof of a goal whose two sides are one node: `.Reflexivity`.
fn reflexivity(check: &mut Ck<'_>, lemmas: &Lemmas, opened: &Opened) -> Elab<Value<Unknown>> {
    let Goal::Equal { of, left, .. } = opened.goal else {
        unreachable!("an equation");
    };
    let type_ = check.member_applied(lemmas.equal, &[of, left, left])?.0;
    Ok(check
        .constructor_fields(type_, 0, &[])?
        .and_then(|at| at.value)
        .ok_or(luminus_kernel::Wrong::Malformed)?)
}

/// Gives the closure a hypothesis that is an equation or a difference.
fn given(
    check: &mut Ck<'_>,
    reader: &mut Reader,
    proof: Value<Unknown>,
    type_: Value<Unknown>,
) -> Elab<()> {
    // A record of facts is read by its fields, each a record met once on
    // the way down: a hypothesis that is a proposition is in scope whole,
    // and a lemma of several facts gives one.
    let mut work = vec![(proof, type_, Vec::new())];
    while let Some((proof, type_, inside)) = work.pop() {
        if check.holds_unknown(type_)? {
            continue;
        }
        if let Some([of, left, right]) = check.equal_sides(type_)? {
            let left = intern(check, reader, left, of)?;
            let right = intern(check, reader, right, of)?;
            if left != right {
                reader.closure.equation(left, right);
                reader.equations.push(Given { proof, type_ });
            }
            continue;
        }
        if let Some(equation) = check.negated(type_)? {
            if let Some([of, left, right]) = check.equal_sides(equation)?
                && !reader.equations_only
            {
                let left = intern(check, reader, left, of)?;
                let right = intern(check, reader, right, of)?;
                reader.closure.difference(left, right);
                reader.differences.push(Given { proof, type_ });
            }
            continue;
        }
        if let Some([of, scrutinee, call]) = exclusion(check, type_)? {
            let scrutinee = intern(check, reader, scrutinee, of)?;
            let call = intern(check, reader, call, of)?;
            let excluded = reader.closure.applied(call).and_then(|(head, _)| {
                let form = reader.closure.head_form(head).constructor.as_ref()?;
                Some((form.of, form.number))
            });
            if let Some((of, number)) = excluded
                && !reader.equations_only
            {
                reader.closure.excluded(scrutinee, of, number);
                reader.exclusions.push(Given { proof, type_ });
            }
            continue;
        }
        let Ok(Some((fields, _))) = crate::expression::field_signs(check, type_) else {
            continue;
        };
        let head = crate::unify::head_of(check, type_)?;
        if head.is_some() && inside.contains(&head) {
            continue;
        }
        let mut inside = inside;
        inside.push(head);
        let Some(mut telescope) = fields.telescope else {
            continue;
        };
        for field in 0..fields.count {
            let field_type = check.parameter(&telescope)?;
            let field_value = check.field_of(proof, field as u32)?;
            check.give(&mut telescope, field_value)?;
            work.push((field_value, field_type, inside.clone()));
        }
    }
    Ok(())
}

/// A hypothesis of a default branch, `function (fields, Equal(s,
/// .C(fields))) -> Empty` with a field or more: the type of `s`, `s`, and
/// `.C` at new variables for its fields. With no field it is a
/// difference, read as one.
fn exclusion(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<[Value<Unknown>; 3]>> {
    if !matches!(check.weak_head(type_)?, Value::FunctionType(_)) {
        return Ok(None);
    }
    let mut telescope = check.telescope(type_)?;
    let count = telescope.count() as usize;
    if count < 2 {
        return Ok(None);
    }
    let mut fields = Vec::with_capacity(count - 1);
    for _ in 1..count {
        fields.push(check.bind(&mut telescope)?);
    }
    let equation = check.parameter(&telescope)?;
    let Some([of, scrutinee, call]) = check.equal_sides(equation)? else {
        return Ok(None);
    };
    // Of a `type` with an index, the equation is of the tuples of the
    // indices and the value: the scrutinee and the constructor are the
    // last fields.
    let [of, scrutinee, call] = match check.weak_head(of)? {
        Value::TupleType(_) => match indexed_last(check, [of, scrutinee, call])? {
            Some(last) => last,
            None => return Ok(None),
        },
        _ => [of, scrutinee, call],
    };
    check.bind(&mut telescope)?;
    let result = check.result(&telescope)?;
    if !matches!(check.known_head(result)?, Some(luminus_terms::Known::Empty)) {
        return Ok(None);
    }
    // The constructor at its parameters, then at the fields in order.
    let weak = check.weak_head(call)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some(parameters) = arguments.count().checked_sub(fields.len()) else {
        return Ok(None);
    };
    for (position, field) in fields.iter().enumerate() {
        if check.argument_at(arguments, parameters + position)? != *field {
            return Ok(None);
        }
    }
    Ok(Some([of, scrutinee, call]))
}

/// Of an equation of two tuples, the type of the last field and the last
/// field of each; none where the type has no field.
fn indexed_last(
    check: &mut Ck<'_>,
    [of, left, right]: [Value<Unknown>; 3],
) -> Elab<Option<[Value<Unknown>; 3]>> {
    let Some((fields, _)) = crate::expression::field_signs(check, of)? else {
        return Ok(None);
    };
    let (Some(mut telescope), Some(last)) = (fields.telescope, fields.count.checked_sub(1)) else {
        return Ok(None);
    };
    for field in 0..last {
        let value = check.field_of(left, field as u32)?;
        check.give(&mut telescope, value)?;
    }
    let type_ = check.parameter(&telescope)?;
    let last = last as u32;
    Ok(Some([
        type_,
        check.field_of(left, last)?,
        check.field_of(right, last)?,
    ]))
}

/// The node of a value of a type, brought to its normal form one level at
/// a time.
fn intern<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    value: Value<Unknown>,
    type_: Value<Unknown>,
) -> Elab<Node> {
    check.nested(|check| intern_level(check, reader, value, type_, false))
}

/// The node of a value as it stands, a value of a record not read as its
/// constructor: what a field of it is the field of.
fn intern_plain<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    value: Value<Unknown>,
    type_: Value<Unknown>,
) -> Elab<Node> {
    check.nested(|check| intern_level(check, reader, value, type_, true))
}

/// The node of a value, or the one it was read as before. Inside the
/// expansion of a record a value may read as a leaf that it does not read
/// as outside, so what is read there is not kept.
fn intern_level<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    value: Value<Unknown>,
    type_: Value<Unknown>,
    plain: bool,
) -> Elab<Node> {
    let key = (value, plain);
    if let Some(&(read_at, node)) = reader.interned.get(&key)
        && check.converts_as_it_stands(read_at, type_)?
    {
        return Ok(node);
    }
    let node = intern_once(check, reader, value, type_, plain)?;
    if reader.expanding.is_empty() {
        reader.interned.insert(key, (type_, node));
    }
    Ok(node)
}

fn intern_once<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    value: Value<Unknown>,
    type_: Value<Unknown>,
    plain: bool,
) -> Elab<Node> {
    let read = computed(check, value)?;
    let (shape, forced) = check.shape(read)?;
    // A value of a record that is no constructor is read as the
    // constructor at its fields (`language/theory.md`, Eta).
    let written_with_constructor = match shape {
        Shape::Tuple(_) => true,
        Shape::Rigid(mentioned, _) => {
            let declaration = match mentioned.block {
                Some(block) => block.declaration(mentioned.member),
                None => check.run().writer.declaration(mentioned.member),
            };
            matches!(
                declaration,
                Some(luminus_terms::Declaration::Constructor { .. })
            )
        }
        _ => false,
    };
    if !plain
        && !written_with_constructor
        && let Some(node) = eta(check, reader, forced, type_)?
    {
        return Ok(node);
    }
    if let Shape::Tuple(arguments) = shape
        && let Some(node) = tuple_node(check, reader, forced, type_, arguments)?
    {
        return Ok(node);
    }
    if let Shape::Neutral(neutral) = shape
        && let Some(node) = field_node(check, reader, neutral, forced, type_)?
    {
        return Ok(node);
    }
    let applied = match shape {
        Shape::Rigid(mentioned, arguments) => Some((mentioned.block, mentioned.member, arguments)),
        Shape::Neutral(neutral) => called(check, neutral)
            .map(|(block, member, arguments)| (block, member, Some(arguments))),
        _ => None,
    };
    if let Some((block, member, arguments)) = applied {
        let values = match arguments {
            Some(arguments) => (0..arguments.count())
                .map(|position| check.argument_at(arguments, position))
                .collect::<Result<Vec<_>, _>>()?,
            None => Vec::new(),
        };
        if let Some(callee_type) = check.head_type(forced)?
            && let Some(head) = head_of(check, reader, block, member, callee_type)?
            && reader.closure.head_form(head).positions.len() == values.len()
        {
            let mut nodes = Vec::with_capacity(values.len());
            if !values.is_empty() {
                let mut telescope = check.telescope(callee_type)?;
                for &argument in &values {
                    let argument_type = check.parameter(&telescope)?;
                    nodes.push(intern(check, reader, argument, argument_type)?);
                    check.give(&mut telescope, argument)?;
                }
            }
            let node = reader.closure.apply(head, &nodes);
            if node.0 as usize == reader.nodes.len() {
                reader.nodes.push(Read {
                    value: forced,
                    type_,
                    callee: Some(callee_type),
                });
            }
            return Ok(node);
        }
    }
    if let Shape::Local(local) = shape {
        if let Some(&node) = reader.locals.get(&local) {
            return Ok(node);
        }
        let node = leaf(reader, forced, type_);
        reader.locals.insert(local, node);
        return Ok(node);
    }
    // A leaf is one with a leaf of its type it converts with.
    for at in 0..reader.others.len() {
        let other = reader.others[at];
        let read = &reader.nodes[other.0 as usize];
        let (other_value, other_type) = (read.value, read.type_);
        if check.converts_as_it_stands(other_type, type_)?
            && check.converts_as_it_stands(other_value, forced)?
        {
            return Ok(other);
        }
    }
    let node = leaf(reader, forced, type_);
    reader.others.push(node);
    Ok(node)
}

/// A value computed as far as it goes, a call opened one step at a time:
/// where what a call opens to is stuck, the last call met, as it stands,
/// whose arguments are then read (`language/proofs.md`, Decided
/// arithmetic, Terms: a stuck call is an atom), read as written
/// (`Check::read_through`).
fn computed(check: &mut Ck<'_>, value: Value<Unknown>) -> Elab<Value<Unknown>> {
    let mut at = check.read_through(value)?;
    let mut last_call = None;
    loop {
        match at {
            Value::Neutral(neutral) if called(check, neutral).is_some() => {
                last_call = Some(at);
                match check.unfold(neutral)? {
                    Some(next) if check.force(next)? != at => at = check.force(next)?,
                    _ => break,
                }
            }
            Value::Neutral(neutral) => {
                // One step, so that a call it opens to is met; a step that
                // gives the same stuck value again is none.
                if let Some(next) = check.unfold(neutral)? {
                    let next = check.force(next)?;
                    if !same_stuck(check, at, next) {
                        at = next;
                        continue;
                    }
                }
                let weak = check.weak_head(at)?;
                if weak == at {
                    break;
                }
                at = weak;
            }
            Value::Local(local) => {
                // A binding is its value.
                if let Some(next) = check.local_value(local) {
                    at = check.read_through(next)?;
                    continue;
                }
                let weak = check.weak_head(at)?;
                if weak == at {
                    break;
                }
                at = weak;
            }
            _ => break,
        }
    }
    Ok(match (at, last_call) {
        (Value::Neutral(_), Some(call)) => call,
        _ => at,
    })
}

/// Whether a value a step gave is the stuck value it was given, made
/// again: one head, one elimination of one kind, of one value.
fn same_stuck(check: &Ck<'_>, before: Value<Unknown>, after: Value<Unknown>) -> bool {
    if before == after {
        return true;
    }
    let (Value::Neutral(before), Value::Neutral(after)) = (before, after) else {
        return false;
    };
    let (one, other) = (check.neutral(before), check.neutral(after));
    let heads = match (one.head, other.head) {
        (HeadShape::Local(one), HeadShape::Local(other)) => one == other,
        (HeadShape::Definition(one), HeadShape::Definition(other)) => {
            one.member == other.member
                && one.block.map(std::sync::Arc::as_ptr) == other.block.map(std::sync::Arc::as_ptr)
        }
        _ => false,
    };
    heads
        && one.of == other.of
        && std::mem::discriminant(&one.elimination) == std::mem::discriminant(&other.elimination)
        && match (one.elimination, other.elimination) {
            (Some(EliminationShape::Match(_)), Some(EliminationShape::Match(_))) | (None, None) => {
                true
            }
            (Some(EliminationShape::Project(one)), Some(EliminationShape::Project(other))) => {
                one == other
            }
            (
                Some(EliminationShape::Address(_, one)),
                Some(EliminationShape::Address(_, other)),
            ) => one == other,
            _ => false,
        }
}

/// The member and the arguments of a call of a definition, where a
/// neutral is one.
pub(crate) fn called<'s>(
    check: &Ck<'s>,
    neutral: luminus_kernel::Neutral<Unknown>,
) -> Option<(
    Option<&'s std::sync::Arc<luminus_terms::Block>>,
    Member,
    luminus_kernel::Arguments,
)> {
    let shape = check.neutral(neutral);
    let (HeadShape::Definition(mentioned), Some(EliminationShape::Apply(arguments))) =
        (shape.head, shape.elimination)
    else {
        return None;
    };
    // The call eliminates the head itself, or the head alone.
    if let Some(of) = shape.of
        && check.neutral(of).elimination.is_some()
    {
        return None;
    }
    Some((mentioned.block, mentioned.member, arguments))
}

/// A value of a `type` of one constructor and no index that is not
/// written with it, read as that constructor at its fields (`language/
/// theory.md`, Eta): the node of the constructor's value. None for a
/// value of any other type, of a proposition, or of a record the reading
/// is already inside, which reaches itself through its fields.
fn eta<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    value: Value<Unknown>,
    type_: Value<Unknown>,
) -> Elab<Option<Node>> {
    let Some(fields) = check.fields(type_)? else {
        return Ok(None);
    };
    if check.is_proposition(type_)? {
        return Ok(None);
    }
    let mut values = Vec::with_capacity(fields.count);
    for field in 0..fields.count {
        let Ok(projected) = check.field_of(value, field as u32) else {
            return Ok(None);
        };
        values.push(projected);
    }
    if fields.of_tuple {
        let Some(head) = tuple_head(check, reader, type_, fields.count)? else {
            return Ok(None);
        };
        let mut nodes = Vec::with_capacity(values.len());
        if let Some(mut telescope) = fields.telescope {
            for &field in &values {
                let field_type = check.parameter(&telescope)?;
                nodes.push(intern(check, reader, field, field_type)?);
                check.give(&mut telescope, field)?;
            }
        }
        let node = reader.closure.apply(head, &nodes);
        if node.0 as usize == reader.nodes.len() {
            reader.nodes.push(Read {
                value,
                type_,
                callee: Some(type_),
            });
        }
        return Ok(Some(node));
    }
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(former, _), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let key = (
        former
            .block
            .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        former.member,
    );
    if reader.expanding.contains(&key) {
        return Ok(None);
    }
    let Ok(Some(built)) = check
        .constructor_fields(type_, 0, &values)
        .map(|at| at.and_then(|at| at.value))
    else {
        return Ok(None);
    };
    reader.expanding.push(key);
    let node = intern(check, reader, built, type_);
    reader.expanding.pop();
    let node = node?;
    // The node stands for the value as it was met, which converts with
    // the constructor at its fields.
    if reader.closure.applied(node).is_some() {
        reader.nodes[node.0 as usize].value = value;
    }
    Ok(Some(node))
}

/// The node of a tuple written out: the head of the tuples of its type
/// at the nodes of its fields. None where its type is no tuple type.
fn tuple_node<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    value: Value<Unknown>,
    type_: Value<Unknown>,
    arguments: luminus_kernel::Arguments,
) -> Elab<Option<Node>> {
    let Some(fields) = check.fields(type_)? else {
        return Ok(None);
    };
    if !fields.of_tuple || fields.count != arguments.count() {
        return Ok(None);
    }
    let Some(head) = tuple_head(check, reader, type_, fields.count)? else {
        return Ok(None);
    };
    let mut nodes = Vec::with_capacity(fields.count);
    if let Some(mut telescope) = fields.telescope {
        for position in 0..fields.count {
            let field = check.argument_at(arguments, position)?;
            let field_type = check.parameter(&telescope)?;
            nodes.push(intern(check, reader, field, field_type)?);
            check.give(&mut telescope, field)?;
        }
    }
    let node = reader.closure.apply(head, &nodes);
    if node.0 as usize == reader.nodes.len() {
        reader.nodes.push(Read {
            value,
            type_,
            callee: Some(type_),
        });
    }
    Ok(Some(node))
}

/// The head of the tuples of a tuple type: a constructor of one case,
/// which takes apart each field whose type reads no other; a field a
/// later one reads is fixed. One head for types that convert.
fn tuple_head(
    check: &mut Ck<'_>,
    reader: &mut Reader,
    type_: Value<Unknown>,
    count: usize,
) -> Elab<Option<Head>> {
    for &(other, head) in &reader.tuples {
        if check.converts_as_it_stands(other, type_)? {
            return Ok(Some(head));
        }
    }
    let Some(fields) = check.fields(type_)? else {
        return Ok(None);
    };
    let mut types = Vec::with_capacity(count);
    let mut locals = Vec::with_capacity(count);
    if let Some(mut telescope) = fields.telescope {
        for _ in 0..count {
            types.push(check.parameter(&telescope)?);
            match check.bind(&mut telescope)? {
                Value::Local(local) => locals.push(local),
                _ => return Ok(None),
            }
        }
    }
    let mut positions = Vec::with_capacity(count);
    let mut taken_apart = Vec::with_capacity(count);
    for position in 0..count {
        let mut read_later = false;
        for later in &types[position + 1..] {
            if check.names_any_through(*later, &[locals[position]], &[])? {
                read_later = true;
                break;
            }
        }
        let number = matches!(
            check.numeric(types[position]),
            Ok(Numeric::Natural | Numeric::Integer)
        );
        positions.push(if read_later {
            Position::Fixed
        } else if check.is_proposition(types[position])? {
            Position::Skipped
        } else {
            Position::Compared { number }
        });
        taken_apart.push(!check.names_any_through(types[position], &locals[..position], &[])?);
    }
    let of = reader.formers.len() as u32 + reader.tuples.len() as u32 + (1 << 30);
    let head = reader.closure.head(HeadForm {
        positions,
        constructor: Some(Constructor {
            of,
            number: 0,
            fields: vec![true; count],
            taken_apart,
        }),
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind: Calls::Tuple,
        parameters: 0,
        dependents: vec![Vec::new(); count],
    });
    reader.tuples.push((type_, head));
    Ok(Some(head))
}

/// The node of a field of a value that waits: the head of that field of
/// its type applied to the node of the value as it stands
/// (`language/proofs.md`, Decided equality: a field is the function that
/// takes it). None for a neutral that is no field, or a field of a value
/// whose type is not found.
fn field_node<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    neutral: luminus_kernel::Neutral<Unknown>,
    value: Value<Unknown>,
    type_: Value<Unknown>,
) -> Elab<Option<Node>> {
    let shape = check.neutral(neutral);
    let Some(EliminationShape::Project(field)) = shape.elimination else {
        return Ok(None);
    };
    let subject = match (shape.of, shape.head) {
        (Some(of), _) => Value::Neutral(of),
        (None, HeadShape::Local(local)) => Value::Local(local),
        (None, HeadShape::Member(member)) => member,
        _ => return Ok(None),
    };
    let Some(subject_type) = check.type_of_waiting(subject)? else {
        return Ok(None);
    };
    let Some(head) = field_head(check, reader, field, subject_type)? else {
        return Ok(None);
    };
    let subject = intern_plain(check, reader, subject, subject_type)?;
    let node = reader.closure.apply(head, &[subject]);
    if node.0 as usize == reader.nodes.len() {
        reader.nodes.push(Read {
            value,
            type_,
            callee: Some(subject_type),
        });
    }
    Ok(Some(node))
}

/// The head of a field of a record type: one argument, compared where the
/// field's type reads no field before it, so that it does not read the
/// value. One head for types that convert.
fn field_head(
    check: &mut Ck<'_>,
    reader: &mut Reader,
    field: u32,
    type_: Value<Unknown>,
) -> Elab<Option<Head>> {
    for &(number, other, head) in &reader.fields {
        if number == field && check.converts_as_it_stands(other, type_)? {
            return Ok(Some(head));
        }
    }
    let Some(fields) = check.fields(type_)? else {
        return Ok(None);
    };
    let Some(mut telescope) = fields.telescope else {
        return Ok(None);
    };
    // The parameters of a constructor are given already: the binders left
    // are its fields.
    let mut locals = Vec::new();
    let mut reads_value = false;
    for at in 0..fields.count {
        let binder_type = check.parameter(&telescope)?;
        if at == field as usize {
            reads_value = check.names_any_through(binder_type, &locals, &[])?;
            break;
        }
        if let Value::Local(local) = check.bind(&mut telescope)? {
            locals.push(local);
        }
    }
    let position = if reads_value {
        Position::Fixed
    } else {
        Position::Compared { number: false }
    };
    let head = reader.closure.head(HeadForm {
        positions: vec![position],
        constructor: None,
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind: Calls::Field(field),
        parameters: 0,
        dependents: vec![Vec::new()],
    });
    reader.fields.push((field, type_, head));
    Ok(Some(head))
}

fn leaf(reader: &mut Reader, value: Value<Unknown>, type_: Value<Unknown>) -> Node {
    let node = reader.closure.leaf();
    debug_assert_eq!(node.0 as usize, reader.nodes.len());
    reader.nodes.push(Read {
        value,
        type_,
        callee: None,
    });
    node
}

/// The head of a member, read off its type once: none where it is no
/// head the closure reads, whose calls are then leaves.
fn head_of<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    block: Option<&'s std::sync::Arc<luminus_terms::Block>>,
    member: Member,
    type_: Value<Unknown>,
) -> Elab<Option<Head>> {
    let key = (
        block.map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        member,
    );
    if let Some(&head) = reader.heads.get(&key) {
        return Ok(head);
    }
    let import = match block {
        Some(block) => check.run_mut().import(block, member),
        None => Import::Own(member),
    };
    let declaration = match block {
        Some(block) => block.declaration(member),
        None => check.run().writer.declaration(member),
    };
    let head = match declaration {
        Some(declaration) => read_head(check, reader, import, block, key, declaration, type_)?,
        None => None,
    };
    reader.heads.insert(key, head);
    Ok(head)
}

fn read_head<'s>(
    check: &mut Ck<'s>,
    reader: &mut Reader,
    import: Import,
    block: Option<&'s std::sync::Arc<luminus_terms::Block>>,
    key: (usize, Member),
    declaration: luminus_terms::Declaration,
    type_: Value<Unknown>,
) -> Elab<Option<Head>> {
    let mut types = Vec::new();
    let mut locals = Vec::new();
    let mut result = type_;
    if let Value::FunctionType(_) = check.weak_head(type_)? {
        let mut telescope = check.telescope(type_)?;
        for _ in 0..telescope.count() {
            types.push(check.parameter(&telescope)?);
            match check.bind(&mut telescope)? {
                Value::Local(local) => locals.push(local),
                _ => return Ok(None),
            }
        }
        result = check.result(&telescope)?;
    }
    // A binder the result or a later binder that is no proposition reads
    // is fixed; one only later propositions read is compared, and those
    // are its dependents, which a congruence takes with it.
    let mut propositions = Vec::with_capacity(types.len());
    for type_ in &types {
        propositions.push(check.is_proposition(*type_)?);
    }
    let mut positions = Vec::with_capacity(types.len());
    let mut dependents = vec![Vec::new(); types.len()];
    for position in 0..types.len() {
        let mut fixed = check.names_any_through(result, &[locals[position]], &[])?;
        for later in position + 1..types.len() {
            if check.names_any_through(types[later], &[locals[position]], &[])? {
                if propositions[later] {
                    dependents[position].push(later);
                } else {
                    fixed = true;
                }
            }
        }
        positions.push(if fixed {
            Position::Fixed
        } else if propositions[position] {
            Position::Skipped
        } else {
            let number = matches!(
                check.numeric(types[position]),
                Ok(Numeric::Natural | Numeric::Integer)
            );
            Position::Compared { number }
        });
    }
    let mut parameters = 0;
    let constructor = match declaration {
        luminus_terms::Declaration::Constructor { former, number, .. } => {
            let former_declaration = match block {
                Some(block) => block.declaration(former),
                None => check.run().writer.declaration(former),
            };
            let Some(luminus_terms::Declaration::Former {
                parameters: count, ..
            }) = former_declaration
            else {
                return Ok(None);
            };
            parameters = (count as usize).min(types.len());
            let former_key = (key.0, former);
            let next = reader.formers.len() as u32;
            let of = *reader.formers.entry(former_key).or_insert(next);
            let quotient = reader.quotient == Some(former_key);
            let fields: Vec<bool> = (0..types.len()).map(|at| at >= parameters).collect();
            let mut taken_apart = Vec::with_capacity(types.len());
            for at in 0..types.len() {
                let apart = !quotient
                    && at >= parameters
                    && !check.names_any_through(types[at], &locals[parameters..at], &[])?;
                taken_apart.push(apart);
            }
            Some(Constructor {
                of,
                number,
                fields,
                taken_apart,
            })
        }
        _ => None,
    };
    let head = reader.closure.head(HeadForm {
        positions,
        constructor,
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind: Calls::Member(import),
        parameters,
        dependents,
    });
    Ok(Some(head))
}

/// A proof that two numbers are equal, which the arithmetic decides,
/// quietly, from the hypotheses: none where it does not.
fn numbers_equal(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    hypotheses: &[(Value<Unknown>, Value<Unknown>)],
    left: Node,
    right: Node,
) -> Elab<Option<Given>> {
    let (of, one, other) = (
        reader.nodes[left.0 as usize].type_,
        reader.nodes[left.0 as usize].value,
        reader.nodes[right.0 as usize].value,
    );
    let goal = check.member_applied(lemmas.equal, &[of, one, other])?.0;
    let trial = crate::elaboration::attempt(check);
    let made = (|| {
        let (hole, typed) = check.hole_of(goal)?;
        let at = check.run().unknowns.entry(hole).place.at;
        let closing = std::mem::replace(&mut check.run_mut().closing, true);
        let decided = crate::unify::in_own_scope(check, hole, |check, own| {
            crate::decided::decided_from_hypotheses(check, own, goal, at, hypotheses)
        });
        check.run_mut().closing = closing;
        Ok::<_, crate::elaboration::Stop>((decided?, hole, typed))
    })();
    match made {
        Ok((Decided::Filled, _, typed)) => {
            crate::elaboration::keep(check, trial);
            let proof = check.value(&typed)?;
            Ok(Some(Given { proof, type_: goal }))
        }
        Ok(_) => {
            crate::elaboration::give_up(check, trial);
            Ok(None)
        }
        Err(crate::elaboration::Stop::Refusal(_)) => {
            crate::elaboration::give_up(check, trial);
            Ok(None)
        }
        Err(stop) => {
            crate::elaboration::give_up(check, trial);
            Err(stop)
        }
    }
}

/// The steps written so far, and the place each step of the closure's
/// explanation was written at.
struct Writing {
    steps: Vec<ProofStep>,
    placed: HashMap<u32, usize>,
}

impl Writing {
    fn push(&mut self, type_: Value<Unknown>, value: Part) -> usize {
        self.steps.push(ProofStep {
            type_: Part::Value(type_),
            value,
        });
        self.steps.len() - 1
    }
}

/// Writes the steps of an explanation up to `last`, each once, and gives
/// the place of the last.
fn written(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    steps: &[Step],
    last: u32,
) -> Elab<usize> {
    for place in 0..=last {
        if writing.placed.contains_key(&place) {
            continue;
        }
        let at = written_step(check, reader, lemmas, writing, steps, place)?;
        writing.placed.insert(place, at);
    }
    Ok(writing.placed[&last])
}

/// The type of an equation of two nodes, at the type of the first.
fn equation_of(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    left: Node,
    right: Node,
) -> Elab<Value<Unknown>> {
    let node = |at: Node| &reader.nodes[at.0 as usize];
    let (of, left, right) = (node(left).type_, node(left).value, node(right).value);
    Ok(check.member_applied(lemmas.equal, &[of, left, right])?.0)
}

/// Writes one step of an explanation, every step it names written.
fn written_step(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    steps: &[Step],
    place: u32,
) -> Elab<usize> {
    let step = &steps[place as usize];
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let of = reader.nodes[step.left.0 as usize].type_;
    Ok(match &step.by {
        By::Given(given) => {
            let given = reader.equations[*given as usize];
            writing.push(given.type_, Part::Value(given.proof))
        }
        By::Symmetry(before) => {
            let type_ = equation_of(check, reader, lemmas, step.left, step.right)?;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.symmetry)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(step.right)),
                    Part::Value(value_of(step.left)),
                    Part::Step(writing.placed[before]),
                ],
            );
            writing.push(type_, value)
        }
        By::Transitivity(first, second) => {
            let middle = steps[*first as usize].right;
            let type_ = equation_of(check, reader, lemmas, step.left, step.right)?;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.transitivity)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(step.left)),
                    Part::Value(value_of(middle)),
                    Part::Value(value_of(step.right)),
                    Part::Step(writing.placed[first]),
                    Part::Step(writing.placed[second]),
                ],
            );
            writing.push(type_, value)
        }
        By::Congruence(proofs) => {
            let proofs: Vec<(u32, usize)> = proofs
                .iter()
                .map(|(position, at)| (*position, writing.placed[at]))
                .collect();
            congruence(
                check, reader, lemmas, writing, step.left, step.right, &proofs,
            )?
        }
        By::Field {
            step: before,
            position,
        } => {
            let calls = steps[*before as usize].left;
            let (constructor, _) = reader.closure.applied(calls).expect("a call");
            let parameters = reader.callees[constructor.0 as usize].parameters as u32;
            let type_ = equation_of(check, reader, lemmas, step.left, step.right)?;
            writing.push(
                type_,
                Part::Field(
                    Box::new(Part::Step(writing.placed[before])),
                    position - parameters,
                ),
            )
        }
    })
}

/// The congruence of two calls of one head whose arguments differ at the
/// positions of `proofs`, each with the place of the step that proves
/// its two arguments equal: `congruence` over the function of one
/// argument, in turn for each, joined by `transitivity`.
fn congruence(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
    proofs: &[(u32, usize)],
) -> Elab<usize> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let import = match reader.callees[head.0 as usize].kind {
        Calls::Member(import) => import,
        Calls::Tuple => {
            return congruence_of_tuples(check, reader, lemmas, writing, left, right, proofs);
        }
        Calls::Field(field) => {
            return congruence_of_field(
                check,
                reader,
                lemmas,
                writing,
                (left, right),
                field,
                proofs,
            );
        }
    };
    let dependents = &reader.callees[head.0 as usize].dependents;
    if proofs
        .iter()
        .any(|&(position, _)| !dependents[position as usize].is_empty())
    {
        return congruence_of_tuple(check, reader, lemmas, writing, left, right, proofs);
    }
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let called = Called {
        import,
        callee: reader.nodes[left.0 as usize]
            .callee
            .ok_or(luminus_kernel::Wrong::Malformed)?,
        result: reader.nodes[left.0 as usize].type_,
    };
    let left_values: Vec<Value<Unknown>> = left_arguments.iter().map(|&at| value_of(at)).collect();
    let right_values: Vec<Value<Unknown>> =
        right_arguments.iter().map(|&at| value_of(at)).collect();
    congruence_over(
        check,
        lemmas,
        writing,
        &called,
        (left_values, value_of(left)),
        (&right_values, value_of(right)),
        proofs,
    )
}

/// The congruence of two calls of one head where a proposition among
/// its arguments reads an argument that differs (`language/proofs.md`,
/// Decided equality: `nth(items, i, p)` and `nth(items, j, q)` are equal
/// where `i` and `j` are): `congruence` over the function of the tuple
/// of the arguments that differ and the propositions that read them, the
/// equality of the tuples being the proof of each argument that differs
/// and the value of `Unit` for each proposition, whose equality it is.
fn congruence_of_tuple(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
    proofs: &[(u32, usize)],
) -> Elab<usize> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let callee = &reader.callees[head.0 as usize];
    let Calls::Member(import) = callee.kind else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let callee_type = reader.nodes[left.0 as usize]
        .callee
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let result_type = reader.nodes[left.0 as usize].type_;
    let mut fields: Vec<usize> = proofs.iter().map(|&(at, _)| at as usize).collect();
    for &(position, _) in proofs {
        fields.extend(callee.dependents[position as usize].iter().copied());
    }
    fields.sort_unstable();
    fields.dedup();
    // The types of the fields, each over a new variable for those before.
    let left_values: Vec<Value<Unknown>> = left_arguments.iter().map(|&at| value_of(at)).collect();
    let mut telescope = check.telescope(callee_type)?;
    let mut binders = Vec::with_capacity(fields.len());
    for (position, &argument) in left_values.iter().enumerate() {
        let type_ = check.parameter(&telescope)?;
        if fields.contains(&position) {
            let variable = check.proof_binder(type_);
            binders.push((variable, Part::Value(type_)));
            check.give(&mut telescope, Value::Local(variable))?;
        } else {
            check.give(&mut telescope, argument)?;
        }
    }
    let tuple_type = Part::TupleType {
        binders: binders.clone(),
    };
    // The function of the tuple: the call at its fields. Its binder is
    // named by a variable, and the body is written over it as parts.
    let whole = check.proof_name();
    let Some(head_value) = head_alone(check, value_of(left), import)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let arguments: Vec<Part> = left_values
        .iter()
        .enumerate()
        .map(
            |(position, &argument)| match fields.iter().position(|&at| at == position) {
                Some(field) => {
                    Part::Field(Box::new(Part::Value(Value::Local(whole))), field as u32)
                }
                None => Part::Value(argument),
            },
        )
        .collect();
    let body = Part::Apply(Box::new(Part::Value(head_value)), arguments);
    // The equality of each field: the proof of an argument that differs,
    // and of a proposition `.Reflexivity` at the right side's, since two
    // proofs of one proposition are one.
    let right_values: Vec<Value<Unknown>> =
        right_arguments.iter().map(|&at| value_of(at)).collect();
    let mut right_types = Vec::with_capacity(right_values.len());
    let mut telescope = check.telescope(callee_type)?;
    for &argument in &right_values {
        right_types.push(check.parameter(&telescope)?);
        check.give(&mut telescope, argument)?;
    }
    let mut equalities = Vec::with_capacity(fields.len());
    for &position in &fields {
        match proofs.iter().find(|&&(at, _)| at as usize == position) {
            Some(&(_, proof)) => equalities.push(Part::Step(proof)),
            None => {
                let (of, proof) = (right_types[position], right_values[position]);
                let type_ = check.member_applied(lemmas.equal, &[of, proof, proof])?.0;
                let reflexivity = check
                    .constructor_fields(type_, 0, &[])?
                    .and_then(|at| at.value)
                    .ok_or(luminus_kernel::Wrong::Malformed)?;
                equalities.push(Part::Value(reflexivity));
            }
        }
    }
    let left_tuple = Part::Tuple(
        fields
            .iter()
            .map(|&position| Part::Value(left_values[position]))
            .collect(),
    );
    let right_tuple = Part::Tuple(
        fields
            .iter()
            .map(|&position| Part::Value(right_values[position]))
            .collect(),
    );
    let type_ = check
        .member_applied(
            lemmas.equal,
            &[result_type, value_of(left), value_of(right)],
        )?
        .0;
    let value = Part::Apply(
        Box::new(Part::Value(lemmas.congruence)),
        vec![
            tuple_type.clone(),
            Part::Value(result_type),
            Part::Function {
                binders: vec![(whole, tuple_type)],
                body: Box::new(body),
            },
            left_tuple,
            right_tuple,
            Part::Tuple(equalities),
        ],
    );
    Ok(writing.push(type_, value))
}

/// The congruence of two tuples of one tuple type: the tuple of the
/// equalities of their fields, which is what `Equal` at a tuple type is,
/// each the proof of fields that differ or `.Reflexivity`.
fn congruence_of_tuples(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
    proofs: &[(u32, usize)],
) -> Elab<usize> {
    let (_, left_arguments) = reader.closure.applied(left).expect("a tuple");
    let (_, right_arguments) = reader.closure.applied(right).expect("a tuple");
    let mut fields = Vec::with_capacity(left_arguments.len());
    for (position, (&one, &other)) in left_arguments.iter().zip(right_arguments).enumerate() {
        match proofs.iter().find(|&&(at, _)| at as usize == position) {
            Some(&(_, proof)) => fields.push(Part::Step(proof)),
            None => {
                // The same field, or two proofs of one proposition.
                let read = &reader.nodes[if one == other { one } else { other }.0 as usize];
                let (of, value) = (read.type_, read.value);
                let type_ = check.member_applied(lemmas.equal, &[of, value, value])?.0;
                let reflexivity = check
                    .constructor_fields(type_, 0, &[])?
                    .and_then(|at| at.value)
                    .ok_or(luminus_kernel::Wrong::Malformed)?;
                fields.push(Part::Value(reflexivity));
            }
        }
    }
    let type_ = equation_of(check, reader, lemmas, left, right)?;
    Ok(writing.push(type_, Part::Tuple(fields)))
}

/// The congruence of a field of two values: `congruence` over the
/// function that takes the field.
fn congruence_of_field(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    (left, right): (Node, Node),
    field: u32,
    proofs: &[(u32, usize)],
) -> Elab<usize> {
    let [(_, proof)] = proofs else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let (_, left_subject) = reader.closure.applied(left).expect("a field");
    let (_, right_subject) = reader.closure.applied(right).expect("a field");
    let read = &reader.nodes[left.0 as usize];
    let (result_type, record) = (
        read.type_,
        read.callee.ok_or(luminus_kernel::Wrong::Malformed)?,
    );
    let variable = check.proof_binder(record);
    let type_ = equation_of(check, reader, lemmas, left, right)?;
    let value = Part::Apply(
        Box::new(Part::Value(lemmas.congruence)),
        vec![
            Part::Value(record),
            Part::Value(result_type),
            Part::Function {
                binders: vec![(variable, Part::Value(record))],
                body: Box::new(Part::Field(
                    Box::new(Part::Value(Value::Local(variable))),
                    field,
                )),
            },
            Part::Value(reader.nodes[left_subject[0].0 as usize].value),
            Part::Value(reader.nodes[right_subject[0].0 as usize].value),
            Part::Step(*proof),
        ],
    );
    Ok(writing.push(type_, value))
}

/// The head of a call alone, unapplied: for a call of a definition the
/// mention the call holds, which is no new mention; for a member that
/// never unfolds, its mention. None for any other value.
fn head_alone(
    check: &mut Ck<'_>,
    call: Value<Unknown>,
    import: Import,
) -> Elab<Option<Value<Unknown>>> {
    match check.force(call)? {
        Value::Neutral(neutral) => {
            let shape = check.neutral(neutral);
            Ok(shape.of.map(Value::Neutral))
        }
        Value::Rigid(_) => Ok(Some(check.member_applied(import, &[])?.0)),
        _ => Ok(None),
    }
}

/// A call as a congruence reads it: its member, the type of its head at
/// its mention, and the type of its result.
struct Called {
    import: Import,
    callee: Value<Unknown>,
    result: Value<Unknown>,
}

/// The congruence of a call at the arguments `left`, whose value it is,
/// and the same call at `right`, whose arguments differ at the positions
/// of `proofs`.
fn congruence_over(
    check: &mut Ck<'_>,
    lemmas: &Lemmas,
    writing: &mut Writing,
    called: &Called,
    (left_arguments, left_value): (Vec<Value<Unknown>>, Value<Unknown>),
    (right_arguments, right_value): (&[Value<Unknown>], Value<Unknown>),
    proofs: &[(u32, usize)],
) -> Elab<usize> {
    let (import, callee_type, result_type) = (called.import, called.callee, called.result);
    let mut current = left_arguments;
    let mut current_value = left_value;
    let mut chain: Option<usize> = None;
    for (turn, &(position, proof)) in proofs.iter().enumerate() {
        let position = position as usize;
        // The type of the argument, under the arguments before it.
        let mut telescope = check.telescope(callee_type)?;
        for argument in &current[..position] {
            check.give(&mut telescope, *argument)?;
        }
        let argument_type = check.parameter(&telescope)?;
        let variable = check.proof_binder(argument_type);
        let mut over = current.clone();
        over[position] = Value::Local(variable);
        let body = check.member_applied(import, &over)?.0;
        let mut next = current.clone();
        next[position] = right_arguments[position];
        let next_value = if turn + 1 == proofs.len() {
            right_value
        } else {
            check.member_applied(import, &next)?.0
        };
        let type_ = check
            .member_applied(lemmas.equal, &[result_type, current_value, next_value])?
            .0;
        let value = Part::Apply(
            Box::new(Part::Value(lemmas.congruence)),
            vec![
                Part::Value(argument_type),
                Part::Value(result_type),
                Part::Function {
                    binders: vec![(variable, Part::Value(argument_type))],
                    body: Box::new(Part::Value(body)),
                },
                Part::Value(current[position]),
                Part::Value(next[position]),
                Part::Step(proof),
            ],
        );
        let step = writing.push(type_, value);
        chain = Some(match chain {
            None => step,
            Some(before) => {
                let start = left_value;
                let type_ = check
                    .member_applied(lemmas.equal, &[result_type, start, next_value])?
                    .0;
                let value = Part::Apply(
                    Box::new(Part::Value(lemmas.transitivity)),
                    vec![
                        Part::Value(result_type),
                        Part::Value(start),
                        Part::Value(current_value),
                        Part::Value(next_value),
                        Part::Step(before),
                        Part::Step(step),
                    ],
                );
                writing.push(type_, value)
            }
        });
        current = next;
        current_value = next_value;
    }
    Ok(chain.expect("a congruence where an argument differs"))
}

/// The refutation of the innermost value in scope whose type no
/// constructor of which can be built (rule 5 of `language/theory.md`,
/// Rules), at the type `motive`: the `match` with no branch on the
/// value, or on its field of such a type, or, of a `type` of several
/// constructors on a variable, the `match` whose branch for each that
/// fits refutes such a field. None where no value in scope is of such a
/// type, or the evidence passes through a value of several constructors
/// that is no variable. O(the depth of the evidence, and the constructors
/// at each level).
pub(crate) fn refuted_by_scope(check: &mut Ck<'_>, motive: Value<Unknown>) -> Elab<Option<Part>> {
    let Some((value, type_)) = crate::unify::never_built_here(check)? else {
        return Ok(None);
    };
    refutation(check, value, Part::Value(value), type_, motive)
}

/// The refutation of a value of a type no constructor of which can be
/// built, written as `part` (`refuted_by_scope`).
fn refutation(
    check: &mut Ck<'_>,
    value: Value<Unknown>,
    part: Part,
    type_: Value<Unknown>,
    motive: Value<Unknown>,
) -> Elab<Option<Part>> {
    check.nested(|check| {
        let never = |check: &mut Ck<'_>, type_| {
            Ok::<_, crate::elaboration::Stop>(matches!(
                check.built(type_),
                Ok(luminus_kernel::Built::Never)
            ))
        };
        // A record or a tuple: its field of such a type.
        if let Some((fields, _)) = crate::expression::field_signs(check, type_)? {
            let Some(mut telescope) = fields.telescope else {
                return Ok(None);
            };
            for field in 0..fields.count as u32 {
                let field_type = check.parameter(&telescope)?;
                let field_value = check.field_of(value, field)?;
                check.give(&mut telescope, field_value)?;
                if never(check, field_type)? {
                    let field_part = Part::Field(Box::new(part), field);
                    return refutation(check, field_value, field_part, field_type, motive);
                }
            }
            return Ok(None);
        }
        let weak = check.weak_head(type_)?;
        let count = match check.shape(weak)? {
            (Shape::Rigid(mentioned, _), _) => check
                .run()
                .constructors(mentioned.block, mentioned.member)
                .map_or(0, <[_]>::len),
            _ => return Ok(None),
        };
        if count == 0 {
            return Ok(Some(Part::NoBranch {
                scrutinee: Box::new(part),
                motive: Box::new(Part::Value(motive)),
            }));
        }
        let Value::Local(variable) = value else {
            return Ok(None);
        };
        let environment = check.run().writer.environment_now();
        let mut branches = Vec::with_capacity(count);
        for number in 0..count as u32 {
            let Some(probe) = check.probe(weak, value, number, environment)? else {
                continue;
            };
            let mut found = None;
            for &field in &probe.fields {
                let Value::Local(local) = field else {
                    continue;
                };
                let field_type = check.local_type(local);
                if never(check, field_type)? {
                    found = Some((local, field_type));
                    break;
                }
            }
            let fields: Vec<Local<Unknown>> = probe
                .fields
                .iter()
                .filter_map(|field| match field {
                    Value::Local(local) => Some(*local),
                    _ => None,
                })
                .collect();
            let whole = fields.len() == probe.fields.len();
            let result = match (found, whole) {
                (Some((local, field_type)), true) => refutation(
                    check,
                    Value::Local(local),
                    Part::Value(Value::Local(local)),
                    field_type,
                    motive,
                ),
                _ => Ok(None),
            };
            check.unprobe(probe);
            let Some(result) = result? else {
                return Ok(None);
            };
            branches.push(ProofCase {
                number,
                fields,
                steps: Vec::new(),
                result,
            });
        }
        Ok(Some(Part::Cases {
            scrutinee: variable,
            motive: Box::new(Part::Value(motive)),
            branches,
        }))
    })
}

/// The proof of `Empty` from a contradiction the closure found.
fn refuted(
    check: &mut Ck<'_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    conflict: &Conflict,
) -> Elab<Part> {
    match conflict {
        Conflict::Disjoint(one, other) => {
            let place = proof_of(check, reader, lemmas, writing, *one, *other)?;
            Ok(Part::NoBranch {
                scrutinee: Box::new(Part::Step(place)),
                motive: Box::new(Part::Value(lemmas.empty)),
            })
        }
        Conflict::Differs(place) => {
            let (left, right) = reader.closure.difference_given(*place);
            let difference = reader.differences[*place as usize];
            let proof = proof_of(check, reader, lemmas, writing, left, right)?;
            Ok(Part::Apply(
                Box::new(Part::Value(difference.proof)),
                vec![Part::Step(proof)],
            ))
        }
        Conflict::Excluded(place, call) => {
            let scrutinee = reader.closure.exclusion_given(*place);
            let exclusion = reader.exclusions[*place as usize];
            let proof = proof_of(check, reader, lemmas, writing, scrutinee, *call)?;
            // The hypothesis at the fields of the call and the proof that
            // the scrutinee is it.
            let (head, arguments) = reader
                .closure
                .applied(*call)
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            let constructor = reader
                .closure
                .head_form(head)
                .constructor
                .as_ref()
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            let fields: Vec<Value<Unknown>> = arguments
                .iter()
                .zip(&constructor.fields)
                .filter(|(_, field)| **field)
                .map(|(node, _)| reader.nodes[node.0 as usize].value)
                .collect();
            let equality =
                excluded_equality(check, reader, lemmas, writing, exclusion, &fields, proof)?;
            let mut parts: Vec<Part> = fields.into_iter().map(Part::Value).collect();
            parts.push(equality);
            Ok(Part::Apply(Box::new(Part::Value(exclusion.proof)), parts))
        }
        Conflict::Cycle(cycle) => cycle_refuted(check, reader, lemmas, writing, cycle),
    }
}

/// The proof of the equation an exclusion takes at the fields of a value
/// of its constructor, given the step that proves the scrutinee that
/// value: that step itself, or of a `type` with an index the tuple of
/// the equalities of the indices and that step, the value cast along
/// indices that convert being the value. Each index is proved as the
/// closure proves its two sides equal, or by `.Reflexivity` where they
/// convert.
fn excluded_equality(
    check: &mut Ck<'_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    exclusion: Given,
    fields: &[Value<Unknown>],
    proof: usize,
) -> Elab<Part> {
    let mut telescope = check.telescope(exclusion.type_)?;
    for &field in fields {
        check.give(&mut telescope, field)?;
    }
    let equation = check.parameter(&telescope)?;
    let Some([of, left, right]) = check.equal_sides(equation)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    if !matches!(check.weak_head(of)?, Value::TupleType(_)) {
        return Ok(Part::Step(proof));
    }
    let Some((signs, _)) = crate::expression::field_signs(check, of)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let mut tuple = signs.telescope.ok_or(luminus_kernel::Wrong::Malformed)?;
    let mut equalities = Vec::with_capacity(signs.count);
    for field in 0..signs.count.saturating_sub(1) as u32 {
        let type_ = check.parameter(&tuple)?;
        let (one, other) = (check.field_of(left, field)?, check.field_of(right, field)?);
        check.give(&mut tuple, one)?;
        let (one_node, other_node) = (
            intern(check, reader, one, type_)?,
            intern(check, reader, other, type_)?,
        );
        if reader.closure.equal(one_node, other_node) {
            let step = proof_of(check, reader, lemmas, writing, one_node, other_node)?;
            equalities.push(Part::Step(step));
        } else {
            let reflexive = check.member_applied(lemmas.equal, &[type_, one, one])?.0;
            let reflexivity = check
                .constructor_fields(reflexive, 0, &[])?
                .and_then(|at| at.value)
                .ok_or(luminus_kernel::Wrong::Malformed)?;
            equalities.push(Part::Value(reflexivity));
        }
    }
    equalities.push(Part::Step(proof));
    Ok(Part::Tuple(equalities))
}

/// The step that proves two nodes of one class equal, written with the
/// steps it needs.
fn proof_of(
    check: &mut Ck<'_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
) -> Elab<usize> {
    if left == right {
        // One node: `.Reflexivity`.
        let node = &reader.nodes[left.0 as usize];
        let (of, value) = (node.type_, node.value);
        let type_ = check.member_applied(lemmas.equal, &[of, value, value])?.0;
        let proof = check
            .constructor_fields(type_, 0, &[])?
            .and_then(|at| at.value)
            .ok_or(luminus_kernel::Wrong::Malformed)?;
        return Ok(writing.push(type_, Part::Value(proof)));
    }
    let (steps, last) = reader.closure.explain(left, right).expect("one class");
    // A fresh explanation numbers its steps from zero.
    writing.placed.clear();
    written(check, reader, lemmas, writing, &steps, last)
}

/// A cycle refuted: with `x` the field the last constructor of the cycle
/// leads back by, and `t` the first constructor with each field of the
/// cycle replaced by the next constructor, down to `x`, the steps prove
/// `x == t`; `t` holds `x` under constructors only, and the function
/// `function (z, same: Equal(z, t[z])) -> Empty { match same { } }`,
/// whose `z` is a variable, is applied to `x` and that proof.
fn cycle_refuted(
    check: &mut Ck<'_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    cycle: &[(Node, u32)],
) -> Elab<Part> {
    let value_of = |reader: &Reader, at: Node| reader.nodes[at.0 as usize].value;
    let &(last, last_position) = cycle.last().expect("a cycle of one constructor or more");
    let x = reader.closure.applied(last).expect("a constructor").1[last_position as usize];
    let of = reader.nodes[x.0 as usize].type_;
    // The term over `x`, built from the last constructor inwards: each
    // constructor's value with its field replaced by the term so far.
    let variable = check.proof_binder(of);
    let (mut over_x, mut over_z) = (value_of(reader, x), Value::Local(variable));
    let mut terms = Vec::with_capacity(cycle.len());
    for &(constructor, position) in cycle.iter().rev() {
        let (head, arguments) = reader.closure.applied(constructor).expect("a constructor");
        let Calls::Member(import) = reader.callees[head.0 as usize].kind else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let mut values: Vec<Value<Unknown>> =
            arguments.iter().map(|&at| value_of(reader, at)).collect();
        values[position as usize] = over_x;
        over_x = check.member_applied(import, &values)?.0;
        values[position as usize] = over_z;
        over_z = check.member_applied(import, &values)?.0;
        terms.push(over_x);
    }
    terms.reverse();
    // `x == c0`, then `c_k == t_k` by congruence at the field of the
    // cycle, from `arg == c_(k+1)` and `c_(k+1) == t_(k+1)`.
    let first = cycle[0].0;
    let mut proof = if x == first {
        None
    } else {
        Some(proof_of(check, reader, lemmas, writing, x, first)?)
    };
    let mut inner: Option<usize> = None;
    for at in (0..cycle.len()).rev() {
        let (constructor, position) = cycle[at];
        let (head, arguments) = reader.closure.applied(constructor).expect("a constructor");
        let field = arguments[position as usize];
        let next_term = if at + 1 == cycle.len() {
            None
        } else {
            Some((cycle[at + 1].0, terms[at + 1]))
        };
        let Some((next_constructor, next_term)) = next_term else {
            // The last constructor is its own term: `t_last` is `c_last`.
            continue;
        };
        // `field == next_term`: `field == c_(k+1)`, then `c_(k+1) ==
        // t_(k+1)` where that is no one node.
        let to_constructor = if field == next_constructor {
            None
        } else {
            Some(proof_of(
                check,
                reader,
                lemmas,
                writing,
                field,
                next_constructor,
            )?)
        };
        let field_type = reader.nodes[field.0 as usize].type_;
        let field_proof = match (to_constructor, inner) {
            (Some(one), Some(two)) => {
                let type_ = check
                    .member_applied(
                        lemmas.equal,
                        &[field_type, value_of(reader, field), next_term],
                    )?
                    .0;
                let value = Part::Apply(
                    Box::new(Part::Value(lemmas.transitivity)),
                    vec![
                        Part::Value(field_type),
                        Part::Value(value_of(reader, field)),
                        Part::Value(value_of(reader, next_constructor)),
                        Part::Value(next_term),
                        Part::Step(one),
                        Part::Step(two),
                    ],
                );
                writing.push(type_, value)
            }
            (Some(one), None) => one,
            (None, Some(two)) => two,
            (None, None) => {
                // The field is the next constructor, which is its own
                // term: so is this constructor.
                inner = None;
                continue;
            }
        };
        // `c_k == t_k`, by congruence at the field.
        let Calls::Member(import) = reader.callees[head.0 as usize].kind else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let callee_type = reader.nodes[constructor.0 as usize]
            .callee
            .ok_or(luminus_kernel::Wrong::Malformed)?;
        let values: Vec<Value<Unknown>> = arguments
            .iter()
            .map(|&node| value_of(reader, node))
            .collect();
        let mut telescope = check.telescope(callee_type)?;
        for argument in &values[..position as usize] {
            check.give(&mut telescope, *argument)?;
        }
        let argument_type = check.parameter(&telescope)?;
        let bound = check.proof_binder(argument_type);
        let mut over = values.clone();
        over[position as usize] = Value::Local(bound);
        let body = check.member_applied(import, &over)?.0;
        let result_type = reader.nodes[constructor.0 as usize].type_;
        let type_ = check
            .member_applied(
                lemmas.equal,
                &[result_type, value_of(reader, constructor), terms[at]],
            )?
            .0;
        let value = Part::Apply(
            Box::new(Part::Value(lemmas.congruence)),
            vec![
                Part::Value(argument_type),
                Part::Value(result_type),
                Part::Function {
                    binders: vec![(bound, Part::Value(argument_type))],
                    body: Box::new(Part::Value(body)),
                },
                Part::Value(value_of(reader, field)),
                Part::Value(next_term),
                Part::Step(field_proof),
            ],
        );
        inner = Some(writing.push(type_, value));
    }
    // `x == t0`.
    let t0 = terms[0];
    let to_term = match (proof.take(), inner) {
        (Some(one), Some(two)) => {
            let type_ = check
                .member_applied(lemmas.equal, &[of, value_of(reader, x), t0])?
                .0;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.transitivity)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(reader, x)),
                    Part::Value(value_of(reader, first)),
                    Part::Value(t0),
                    Part::Step(one),
                    Part::Step(two),
                ],
            );
            writing.push(type_, value)
        }
        (Some(one), None) => one,
        (None, Some(two)) => two,
        (None, None) => unreachable!("a node is not its own constructor"),
    };
    // The refutation, over `z`.
    let same_type = check
        .member_applied(lemmas.equal, &[of, Value::Local(variable), over_z])?
        .0;
    let same = check.proof_binder(same_type);
    let function = Part::Function {
        binders: vec![(variable, Part::Value(of)), (same, Part::Value(same_type))],
        body: Box::new(Part::NoBranch {
            scrutinee: Box::new(Part::Value(Value::Local(same))),
            motive: Box::new(Part::Value(lemmas.empty)),
        }),
    };
    let function_type = Part::FunctionType {
        binders: vec![(variable, Part::Value(of)), (same, Part::Value(same_type))],
        result: Box::new(Part::Value(lemmas.empty)),
    };
    writing.steps.push(ProofStep {
        type_: function_type,
        value: function,
    });
    let refutation = writing.steps.len() - 1;
    Ok(Part::Apply(
        Box::new(Part::Step(refutation)),
        vec![Part::Value(value_of(reader, x)), Part::Step(to_term)],
    ))
}

/// Where the two sides of a goal not proved differ, as a message says
/// it: down the arguments of one head while all but one are equal.
fn differ_at(reader: &Reader, left: Node, right: Node) -> String {
    let mut path = Vec::new();
    let (mut one, mut other) = (left, right);
    while let (Some((head, one_arguments)), Some((other_head, other_arguments))) =
        (reader.closure.applied(one), reader.closure.applied(other))
    {
        if head != other_head {
            break;
        }
        let form = reader.closure.head_form(head);
        let differing: Vec<usize> = (0..one_arguments.len())
            .filter(|&at| {
                !matches!(form.positions[at], Position::Skipped)
                    && !reader.closure.equal(one_arguments[at], other_arguments[at])
            })
            .collect();
        let [at] = differing.as_slice() else {
            break;
        };
        path.push(*at + 1);
        one = one_arguments[*at];
        other = other_arguments[*at];
    }
    if path.is_empty() {
        return "at their heads".to_string();
    }
    let places: Vec<String> = path
        .iter()
        .rev()
        .map(|at| format!("argument {at}"))
        .collect();
    format!("at {}", places.join(" of "))
}
