//! The rounds of decided equality beside the closure: a call that meets
//! a constructor, a value brought to a constructor, the scope read once,
//! and the lemmas the proof names.
//!
//! **A call meets a constructor.** A call whose argument's class holds a
//! constructor or a closed number is equal to what the call computes to
//! at it (`reduced`), its proof a congruence the rules read by
//! conversion: `x == [a, b]` gives `contents(x) == [.Initialized(a),
//! .Initialized(b)]`.
//!
//! **A value brought to a constructor** (`constructed`): the closure of
//! the hypotheses read over the value alone, to the round that gives
//! nothing new, and a constructor of its class, with the proofs of the
//! conditions of the instances it names. A search: whoever asks proves
//! the equation as a part of its goal.
//!
//! Time: a round of `reduced` is O(the calls, each argument's class, and
//! what a call made computes to), each call with each choice of values
//! once, to the round that gives nothing new. Space: the calls reduced.

use super::*;
use luminus_checker_goals::said::Place;

/// A node of the class of a node that is a closed value: a number, or a
/// constructor whose fields are closed. O(the class and what its
/// constructors hold).
fn closed_in_class(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    node: Node,
) -> Stopping<Option<Node>> {
    for &member in reader.closure.class_of(node) {
        if closed(check, reader, member)? {
            return Ok(Some(member));
        }
    }
    Ok(None)
}

/// Whether a node is a closed value: a number written in binary, or a
/// constructor at closed fields.
// tidy(decides shape): decided equality: a node of the closure that is a literal, as written
// tidy(ends): nodes of the closure, each interned after its arguments: no cycle
fn closed(check: &mut Asking<'_, '_>, reader: &Reader, node: Node) -> Stopping<bool> {
    let mut work = vec![node];
    while let Some(at) = work.pop() {
        match reader.closure.applied(at) {
            None => {
                let value = reader.nodes[at.0 as usize].value;
                if !check.typing().shape(value)?.0.literal().is_some() {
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

/// The proof of an equation of two nodes of one class the closure states
/// to the arithmetic, with its type. Where its explanation reads only
/// hypotheses of the scope, a hole the closure solves, a value any
/// question asked in the scope may read: none where the hole is not
/// solved. Where it reads an instance of a rule with a condition, whose
/// conditions are steps of the proof (`conditional.rs`), a local the last
/// of the steps written names, which stand after them in that proof, as
/// a condition does (`goal::Goal::named_part`).
pub(super) fn stated_equal(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    (left, right): (Node, Node),
    steps: &mut Vec<ProofStep>,
) -> Stopping<Option<(Value, Value)>> {
    let type_ = equation_of(&mut check.asking(), reader, lemmas, left, right)?;
    let mut writing = Writing {
        steps: Vec::new(),
        placed: Map::default(),
    };
    let place = proof_of(check, reader, lemmas, &mut writing, left, right)?;
    let after_steps = reader
        .closure
        .explain(left, right)
        .is_some_and(|(explained, _)| {
            explained.iter().any(|step| {
            matches!(step.by, By::Given(place) if reader.equations[place as usize].after_steps)
        })
        });
    if !after_steps {
        return solved_hole(&mut check.checker.rules, type_, &writing, place);
    }
    let value = Proof {
        steps: writing.steps,
        result: Part::Step(place),
    }
    .placed(steps);
    let named = check.checker.rules.writing().proof_binder(type_);
    steps.push(ProofStep {
        type_: Part::Value(type_),
        value,
        names: Some(named),
    });
    Ok(Some((Value::local(named), type_)))
}

/// A hole of a type solved by the steps written, the last at `place`:
/// its value and its type, or none where the rules refuse the proof.
fn solved_hole(
    rules: &mut luminus_rules::Check<'_>,
    type_: Value,
    writing: &Writing,
    place: usize,
) -> Stopping<Option<(Value, Value)>> {
    let (hole, typed) = rules.writing().hole_of(type_)?;
    let written = match rules
        .writing()
        .solve_proof(hole, &[], &writing.steps, &Part::Step(place))
    {
        Ok(written) => written.refused_as_none(),
        Err(refusal) => Err(refusal).refused_as_none(),
    };
    match written {
        Ok(Some(())) => Ok(Some((rules.typing().value(&typed)?, type_))),
        // What waits passes up, once the hole is given up.
        given_up => {
            rules.typing().give_up_entry(hole)?;
            given_up?;
            Ok(None)
        }
    }
}

/// The compared arguments of a call that the closure proves equal to
/// closed values, each with its position, its node and the closed node.
pub(super) fn closed_arguments(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    node: Node,
) -> Stopping<Vec<(usize, Node, Node)>> {
    let Some((head, arguments)) = reader.closure.applied(node) else {
        return Ok(Vec::new());
    };
    let arguments = arguments.to_vec();
    let mut replaced = Vec::new();
    for (position, &argument) in arguments.iter().enumerate() {
        if !replaced_alone(reader, head, position) {
            continue;
        }
        if let Some(closed) = closed_in_class(check, reader, argument)?
            && closed != argument
        {
            replaced.push((position, argument, closed));
        }
    }
    Ok(replaced)
}

/// A call with arguments replaced by nodes of their classes, each a
/// position, the node and the node in its place: the proof that the call
/// is the call on those, a congruence, its type, and where `computes`
/// the node of what that call computes to, the right side of the
/// equation, which conversion reads. None where it computes to nothing
/// new, or where the rules refuse the proof.
pub(super) fn on_values(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    node: Node,
    replaced: &[(usize, Node, Node)],
    computes: bool,
) -> Stopping<Option<(Given, Option<Node>)>> {
    let Some((head, arguments)) = reader.closure.applied(node) else {
        return Ok(None);
    };
    let arguments = arguments.to_vec();
    let value_of = |reader: &Reader, at: Node| reader.nodes[at.0 as usize].value;
    let left_values: Vec<Value> = arguments.iter().map(|&at| value_of(reader, at)).collect();
    let mut right_values = left_values.clone();
    let mut right_nodes = arguments.clone();
    for &(position, _, value) in replaced {
        right_values[position] = value_of(reader, value);
        right_nodes[position] = value;
    }
    let Calls::Member(import) = reader.callees[head.0 as usize].kind else {
        return Ok(None);
    };
    let on_values = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(import),
        &right_values,
    )?
    .0;
    let of = reader.nodes[node.0 as usize].type_;
    let (computed, right) = match computes {
        true => {
            let computed = intern(check, reader, on_values, of)?;
            // A call that computes to nothing new is the congruence the
            // closure takes.
            let same = reader
                .closure
                .applied(computed)
                .is_some_and(|(at, nodes)| at == head && nodes == right_nodes.as_slice());
            if same || reader.closure.equal(node, computed) {
                return Ok(None);
            }
            (Some(computed), reader.nodes[computed.0 as usize].value)
        }
        false => (None, on_values),
    };
    let read = &reader.nodes[node.0 as usize];
    let (of, atom) = (read.type_, read.value);
    let Some(callee) = read.callee else {
        return Ok(None);
    };
    let mut writing = Writing {
        steps: Vec::new(),
        placed: Map::default(),
    };
    let mut proofs = Vec::with_capacity(replaced.len());
    for &(position, argument, value) in replaced {
        let place = proof_of(check, reader, lemmas, &mut writing, argument, value)?;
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
        (&right_values, on_values),
        &proofs,
    )?;
    let type_ = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, atom, right],
    )?
    .0;
    Ok(
        solved_hole(&mut check.checker.rules, type_, &writing, place)?.map(|(proof, type_)| {
            (
                Given {
                    proof,
                    type_,
                    after_steps: false,
                },
                computed,
            )
        }),
    )
}

/// Each call with a compared argument whose class holds a constructor or
/// a closed number, made equal to what the call computes to there
/// (`language/proofs.md`, Decided equality, Constructors): `x == [a, b]`
/// gives `contents(x) == [.Initialized(a), .Initialized(b)]`; where none
/// does, a call of the class at which a rule of computation reads the
/// call on (`stepped_in_class`). Each call with each choice of values
/// once; whether one was made. O(the calls, each argument's class, and
/// what a call made computes to).
pub(super) fn reduced(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    exchange: &mut Exchange,
) -> Stopping<bool> {
    let mut new = false;
    let count = reader.nodes.len();
    for at in 0..count {
        let node = Node(at as u32);
        let Some((head, arguments)) = reader.closure.applied(node) else {
            continue;
        };
        let form = reader.closure.head_form(head);
        if form.constructor.is_some()
            || !matches!(reader.callees[head.0 as usize].kind, Calls::Member(_))
        {
            continue;
        }
        let arguments = arguments.to_vec();
        let mut replaced = Vec::new();
        // A node of the class of an argument is of its type, so a cast
        // position takes it as a compared one does.
        for (position, &argument) in arguments.iter().enumerate() {
            if !replaced_alone(reader, head, position) {
                continue;
            }
            // A closed argument is what its class can give; a closed value
            // computes the call the furthest.
            if closed(&mut check.asking(), reader, argument)? {
                continue;
            }
            let value = match closed_in_class(&mut check.asking(), reader, argument)? {
                Some(closed) => Some(closed),
                None => reader.closure.constructor_in(argument),
            };
            if let Some(value) = value
                && value != argument
            {
                replaced.push((position, argument, value));
            }
        }
        // Where no argument's class holds a value, a call in it at which
        // the call is read on by a rule of computation, as
        // `at_offset(first, 1)` where `first == at_offset(at, 0)`, which
        // the laws of addresses read as `at_offset(at, 1)`: one argument
        // at a time, the first call of its class that gives something new.
        if replaced.is_empty() {
            if let Some(made) =
                stepped_in_class(check, reader, lemmas, exchange, node, head, &arguments)?
            {
                let (given, computed) = made;
                let place = reader.closure.equation(node, computed);
                debug_assert_eq!(place as usize, reader.equations.len());
                reader.equations.push(given);
                new = true;
            }
            continue;
        }
        let key: Vec<u32> = std::iter::once(node.0)
            .chain(replaced.iter().map(|&(_, _, value)| value.0))
            .collect();
        if !exchange.reduced.insert(key) {
            continue;
        }
        if let Some((given, Some(computed))) =
            on_values(check, reader, lemmas, node, &replaced, true)?
        {
            let place = reader.closure.equation(node, computed);
            debug_assert_eq!(place as usize, reader.equations.len());
            reader.equations.push(given);
            new = true;
        }
    }
    Ok(new)
}

/// A call read at a call of the class of one of its compared arguments,
/// where what it computes to there is new: the proof and the node, as
/// `on_values` gives them. Each call with each choice once. O(the
/// compared arguments, each the calls of its class).
fn stepped_in_class(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    exchange: &mut Exchange,
    node: Node,
    head: Head,
    arguments: &[Node],
) -> Stopping<Option<(Given, Node)>> {
    for (position, &argument) in arguments.iter().enumerate() {
        if !replaced_alone(reader, head, position) {
            continue;
        }
        let members: Vec<Node> = reader.closure.class_of(argument).to_vec();
        for member in members {
            if member == argument || reader.closure.applied(member).is_none() {
                continue;
            }
            // Kept apart from the keys of the values in place (`reduced`).
            let key = vec![u32::MAX, node.0, position as u32, member.0];
            if !exchange.reduced.insert(key) {
                continue;
            }
            // Only where a rule of computation steps the call read there:
            // any other call of the class gives a congruence the closure
            // has, and reading each would make the nodes it reads again.
            if !stepped_there(&mut check.asking(), reader, node, position, member)? {
                continue;
            }
            let replaced = [(position, argument, member)];
            if let Some((given, Some(computed))) =
                on_values(check, reader, lemmas, node, &replaced, true)?
            {
                return Ok(Some((given, computed)));
            }
        }
    }
    Ok(None)
}

/// Whether a rule of computation steps the call of `node` with the
/// argument at `position` read as `member` (`Check::rule_read`). O(the
/// arguments, and one walk of the tree of the head's rules).
fn stepped_there(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    node: Node,
    position: usize,
    member: Node,
) -> Stopping<bool> {
    let Some((head, arguments)) = reader.closure.applied(node) else {
        return Ok(false);
    };
    let Calls::Member(import) = reader.callees[head.0 as usize].kind else {
        return Ok(false);
    };
    let mut values: Vec<Value> = arguments
        .iter()
        .map(|at| reader.nodes[at.0 as usize].value)
        .collect();
    values[position] = reader.nodes[member.0 as usize].value;
    let Some((value, _)) = luminus_checker_unification::unify::applied(
        check,
        luminus_rules::Callee::Member(import),
        &values,
    )
    .refused_as_none()?
    else {
        return Ok(false);
    };
    Ok(check.checker.rules.converting().rule_read(value)?.is_some())
}

/// The lemmas of the library a proof is written with; none where the
/// library has them not.
pub(super) fn lemmas(check: &mut Searching<'_, '_>) -> Stopping<Option<Lemmas>> {
    let mention =
        |check: &mut Searching<'_, '_>, name: Role| -> Stopping<Option<(Import, Value)>> {
            let Some(played) = check.checker.members.offered(name) else {
                return Ok(None);
            };
            let import = played.target(check.checker);
            Ok(Some((
                import,
                luminus_checker_unification::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(import),
                    &[],
                )?
                .0,
            )))
        };
    let (
        Some((equal, _)),
        Some((_, symmetry)),
        Some((_, transitivity)),
        Some((_, congruence)),
        Some((_, congruence_with)),
        Some((_, empty)),
    ) = (
        mention(check, Role::Equal)?,
        mention(check, Role::Symmetry)?,
        mention(check, Role::Transitivity)?,
        mention(check, Role::Congruence)?,
        mention(check, Role::CongruenceWith)?,
        mention(check, Role::Empty)?,
    )
    else {
        return Ok(None);
    };
    let equal_arrays = mention(check, Role::EqualContentsGiveEqualArrays)?.map(|(_, value)| value);
    Ok(Some(Lemmas {
        equal,
        symmetry,
        transitivity,
        congruence,
        congruence_with,
        empty,
        equal_arrays,
    }))
}

/// Whether a value is a member of the library, unapplied, at its weak
/// head: the member read, asked of the owner (`roles::plays`).
pub(super) fn is_member(check: &mut Asking<'_, '_>, value: Value, name: Role) -> Stopping<bool> {
    let Some((mentioned, None)) = luminus_checker_unification::shapes::called(
        check,
        luminus_checker_unification::shapes::Stands::AsItStands,
        value,
    )?
    else {
        return Ok(false);
    };
    Ok(luminus_checker_state::roles::plays(
        check.checker,
        mentioned.block,
        mentioned.member,
        name,
    ))
}

/// What a search found.
pub(super) enum Searched {
    /// The proof: its steps and its value.
    Found(Vec<ProofStep>, Part),
    /// This budget was spent: nothing is known.
    Stopped(Budget),
    /// Not proved: where the two sides differ, the
    /// values of the calls the closure read, where cases look, and the
    /// splits it names.
    Unproved(Place, Vec<Value>, Vec<Split>),
}

/// What the closure read of a scope: whether it closed, what it and the
/// arithmetic told each other, and the problem the arithmetic holds.
pub(super) struct Scope {
    pub(super) closed: Closed,
    pub(super) exchange: Exchange,
    pub(super) held: crate::held::Held,
}

/// The hypotheses given to a reader that holds the values asked of, the
/// calls those values and the equations write met as written, and the
/// closure and the arithmetic closed together with the rules with a
/// condition, until the goal, where there is one, is proved or nothing
/// is new (`exchanged`).
pub(super) fn read_scope(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    hypotheses: &[(Value, Value)],
    (asked_of, goal): (&[Value], Option<(Node, Node)>),
    (asked, matching): (&goal::Goal<'_>, &mut crate::conditional::Matching),
) -> Stopping<Scope> {
    for &(proof, type_) in hypotheses {
        given(check, reader, proof, type_)?;
    }
    // The calls the values asked of and the equations write, which the
    // rules with a condition meet as written.
    let mut sides = asked_of.to_vec();
    for &(_, type_) in hypotheses {
        if let Some([_, left, right]) = check.checker.rules.converting().equal_sides(type_)? {
            sides.extend([left, right]);
        }
    }
    for side in sides {
        written_calls(check, reader, side)?;
    }
    let mut exchange = Exchange::default();
    exchange.hypotheses_given(check, reader, 0)?;
    // The arithmetic the pairs are asked of, read where one is.
    let mut held = crate::held::Held::new();
    let closed = exchanged(
        check,
        reader,
        lemmas,
        (hypotheses, &mut held),
        &mut exchange,
        goal,
        (asked, Some(matching)),
    )?;
    Ok(Scope {
        closed,
        exchange,
        held,
    })
}

/// What the closure finds a value to be built by
/// (`language/proofs.md`, Contents: each cell read off a list of
/// contents brought to a constructor where it can).
pub enum Constructed {
    /// A value headed by a constructor that the closure, with the rules
    /// in scope, holds equal to the value asked of, and the proofs of the
    /// conditions of the instances it was read off, which it names: the
    /// steps before any that mentions it.
    Found(Value, Vec<ProofStep>),
    /// No constructor is in its class.
    None,
    /// This budget was spent: nothing is known.
    Stopped(Budget),
}

/// The value of a constructor the closure of the hypotheses of `goal`
/// holds equal to `value` of type `of`, the rules with a condition read
/// at its calls in its rounds: a search, which proposes the constructor;
/// whoever asks proves the equation as a part of its goal, so the
/// closure that decides it is the one that decides every equation.
///
/// Time: the closure's (`search`), with no goal, to the round that gives
/// nothing new; a lookup of the class of the value.
pub fn constructed(
    check: &mut Searching<'_, '_>,
    goal: &goal::Goal<'_>,
    of: Value,
    value: Value,
) -> Stopping<Constructed> {
    let Some(lemmas) = lemmas(check)? else {
        return Ok(Constructed::None);
    };
    let hypotheses = goal.hypotheses(check)?;
    let mut matching = crate::conditional::Matching::default();
    matching.facts = crate::token_facts::Facts::default();
    let found = check.nested(|check| -> Stopping<Result<Option<Value>, Budget>> {
        let mut reader = new_reader();
        let node = intern(check, &mut reader, value, of)?;
        let Scope { closed, .. } = read_scope(
            check,
            &mut reader,
            &lemmas,
            &hypotheses,
            (&[value], None),
            (goal, &mut matching),
        )?;
        Ok(match closed {
            Closed::Stopped => Err(Budget::Merges),
            // A scope that contradicts proves the goal by its
            // contradiction, which the driver asks where this fails.
            Closed::Contradiction(_) => Ok(None),
            Closed::Consistent => Ok(reader
                .closure
                .constructor_in(node)
                .map(|found| reader.value_of(found))),
        })
    })?;
    let mut steps = matching.steps;
    if let Some(budget) = steps.stopped {
        return Ok(Constructed::Stopped(budget));
    }
    Ok(match found {
        Err(budget) => Constructed::Stopped(budget),
        Ok(None) => Constructed::None,
        Ok(Some(found)) => {
            let mut conditions = Vec::new();
            steps.proof_placed(&mut conditions);
            Constructed::Found(found, conditions)
        }
    })
}
