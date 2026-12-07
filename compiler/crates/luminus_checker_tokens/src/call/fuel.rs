//! The fuel of a part whose bodies are in work: a join point alone, or
//! the definitions of a cycle walked again with one order
//! (`luminus_checker`, `measure.rs`), and what a call passes for a binder it leaves out
//! where the binder is such a fuel (`at_call`): inside the part, an
//! unknown kept with where the call stands; at a join point from outside
//! its body, the proof that every natural is accessible at the measure
//! the binder's type reads at the call.
//!
//! Time: at a call, O(the frames of the fuels in work and their
//! definitions).

use crate::view::Tokens;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_unification::view::HoldsAsking;
use luminus_names::names::{At, Place};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Local;
use luminus_rules::Parameter;
use luminus_rules::Typed;
use luminus_rules::Value;
use luminus_rules::terms::{Member, Unknown};

/// A measure the checker may take, with how a reader would write it.
pub struct Candidate {
    pub text: String,
    /// The measure, in the scope of the join point's type.
    pub value: Value,
}

/// What a fuel is the fuel of: a join point, or a definition of a cycle
/// walked again (`again_part`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Callee {
    Join(Local),
    Member(Member),
}

/// A call of a definition of the part in a body of the part. It stood
/// where its fuel was made, under the refinement the rules keep with that
/// unknown (`Check::in_scope_of`).
pub struct Call {
    /// What it passes for the fuel, and that unknown as a value where the
    /// call stands.
    pub fuel: Unknown,
    pub passed: Value,
    pub at: Place,
    /// The definition it calls, by its place in the part.
    pub callee: usize,
    /// How the turn it starts stands to the measure.
    pub turn: Turn,
}

/// How a call of a loop's name stands to the loop's measure
/// (`language/values.md`, How it ends).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Turn {
    /// Its measure goes down.
    Measured,
    /// A turn that waited (`luminus_checker`, `waits.rs`): its measure
    /// need not go down.
    Waited,
    /// A turn of a server loop, which made progress (`luminus_checker`,
    /// `servers.rs`): its measure need not go down.
    Progressed,
    /// A turn that made progress where the loop does not show that its
    /// thread owes nothing: no turn of a server loop, so its measure goes
    /// down, and where none does the error says why.
    Owes,
}

impl Call {
    /// Whether its measure need not go down: it waits, or it is a turn of
    /// a server loop.
    #[must_use]
    pub fn free(&self) -> bool {
        matches!(self.turn, Turn::Waited | Turn::Progressed)
    }
}

/// One definition of a part in work, with its fuel.
pub struct Measured {
    pub callee: Callee,
    /// The position of the fuel among its binders.
    pub position: usize,
    /// Its type, `Accessible(T, less, m)` over three unknowns, in the
    /// scope of the definition's type, and `T`, an unknown of that
    /// scope.
    pub fuel_type: Value,
    pub scope: Unknown,
    pub candidates: Vec<Candidate>,
    /// The fuel binder of its function, once its body is walked.
    pub binder: Option<Local>,
    /// The calls its body makes of the part.
    pub calls: Vec<Call>,
}

/// A part whose bodies are in work, each definition with a fuel: a join
/// point alone, or the definitions of a cycle walked again, which share
/// one order (`language/values.md`, How it ends). `current` is the one
/// whose body is walked.
pub struct Fuel {
    pub members: Vec<Measured>,
    pub current: usize,
}

/// What the binder of the fuel is made of, in the scope of a join
/// point's type where the binders before it stand.
pub struct Made {
    /// An unknown of the scope of the fuel's type: `T`.
    pub scope: Unknown,
    /// The fuel's type, `Accessible(T, less, m)` over three unknowns, in
    /// their scope.
    pub fuel_type: Value,
    pub candidates: Vec<Candidate>,
}

impl Measured {
    pub fn of(callee: Callee, position: usize, made: Made) -> Self {
        Self {
            callee,
            position,
            fuel_type: made.fuel_type,
            scope: made.scope,
            candidates: made.candidates,
            binder: None,
            calls: Vec::new(),
        }
    }
}

/// What a call passes for a binder it leaves out, where the binder is
/// the fuel of a definition of a part in work, or of a join point: inside
/// the part, an unknown kept with where the call stands; at a join point
/// from outside its body, `every_natural_is_accessible(n = m)` at the
/// measure the binder's type reads at the call. None for any other
/// binder. A definition of a cycle walked again is known by the unknown
/// `T` of its fuel's type, which the binder's type holds while the part
/// is in work.
// tidy(as_it_stands): the callee as written: a join point a fuel was found for is called by its
// name
pub fn at_call(
    check: &mut Tokens<'_, '_>,
    function: Value,
    parameter: &Parameter,
    at: At,
) -> Option<Stopping<Typed>> {
    let position = parameter.position;
    // The callee as written: a join point is called by its name.
    if let Some(join) = function.as_it_stands().local()
        && check.tokens.logs.fueled.contains(&(join, position))
    {
        let inside = check.tokens.frames.iter::<Fuel>().find_map(|(at, fuel)| {
            fuel.members
                .iter()
                .position(|measured| {
                    measured.callee == Callee::Join(join) && measured.position == position
                })
                .map(|callee| (at, callee))
        });
        return Some(match inside {
            Some(inside) => inner_call(check, inside, parameter, at),
            None => entry(check, join, parameter, at),
        });
    }
    let members_in_work = check.tokens.frames.iter::<Fuel>().any(|(_, fuel)| {
        fuel.members
            .iter()
            .any(|measured| matches!(measured.callee, Callee::Member(_)))
    });
    if !members_in_work {
        return None;
    }
    match member_callee(check, parameter) {
        Ok(Some(inside)) => Some(inner_call(check, inside, parameter, at)),
        Ok(None) => None,
        Err(stop) => Some(Err(stop)),
    }
}

/// The fuel a call from outside the body passes: the first, at the
/// measure of the values it calls with, of one measure or of the order
/// its body was found to go down by (`fuel_makers`).
fn entry(
    check: &mut Tokens<'_, '_>,
    join: Local,
    parameter: &Parameter,
    at: At,
) -> Stopping<Typed> {
    let measure = measure_of(&mut check.asking(), parameter.expected.type_())?;
    let maker = check
        .tokens
        .logs
        .fuel_makers
        .iter()
        .rev()
        .find(|(of, _)| *of == join)
        .map(|(_, maker)| *maker);
    let value = match maker {
        Some(maker) => {
            luminus_checker_unification::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Value(maker),
                &[measure],
            )?
            .0
        }
        None => {
            let every = check.checker.needed(
                Role::EveryNaturalIsAccessible,
                at,
                "a measure of termination",
            )?;
            luminus_checker_unification::library::applied(&mut check.asking(), every, &[measure])?
        }
    };
    let typed = check.checker.rules.writing().written_typed(value)?;
    crate::call::checked::checked(check, node_of(at)?, typed, parameter.expected)
}

fn inner_call(
    check: &mut Tokens<'_, '_>,
    (inside, callee): (usize, usize),
    parameter: &Parameter,
    at: At,
) -> Stopping<Typed> {
    let (fuel, typed) = luminus_checker_unification::unify::unknown_at(
        check.checker(),
        parameter.expected,
        at,
        Purpose::Made,
    )?;
    let passed = check.typing().value(&typed)?;
    let call = Call {
        fuel,
        passed,
        at: check.checker.here.place(at),
        callee,
        turn: Turn::Measured,
    };
    check.tokens.frames.change::<Fuel, ()>(inside, |part| {
        let current = part.current;
        part.members[current].calls.push(call);
        (
            (),
            Box::new(move |part| {
                part.members[current].calls.pop();
            }),
        )
    });
    Ok(typed)
}

/// The measure a fuel's type reads: `m` of `Accessible(less, m)`.
pub fn measure_of(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    type_: Value,
) -> Stopping<Value> {
    let weak = check.checker.rules.converting().weak_head(type_)?;
    type_argument(&mut check.asking(), weak, 2)?
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// The definition of a cycle in work whose fuel a binder is: its type is
/// `Accessible(T, ...)` with `T` the unknown of that fuel's type.
fn member_callee(
    check: &mut Tokens<'_, '_>,
    parameter: &Parameter,
) -> Stopping<Option<(usize, usize)>> {
    let weak = check
        .checker
        .rules
        .converting()
        .weak_head(parameter.expected.type_())?;
    let Some(of) = type_argument(&mut check.asking(), weak, 0)? else {
        return Ok(None);
    };
    let Some(of) = check.checker.rules.converting().unknown_left(of)? else {
        return Ok(None);
    };
    Ok(check.tokens.frames.iter::<Fuel>().find_map(|(at, fuel)| {
        fuel.members
            .iter()
            .position(|measured| {
                matches!(measured.callee, Callee::Member(_))
                    && measured.scope == of
                    && measured.position == parameter.position
            })
            .map(|callee| (at, callee))
    }))
}

fn node_of(at: At) -> Stopping<luminus_abstract_syntax::Node> {
    match at {
        At::Node(node) => Ok(node),
        At::Text(_) | At::First(_) | At::Before(_) => Err(luminus_rules::Wrong::malformed().into()),
    }
}

/// An argument of a type that is a former at its arguments.
pub fn type_argument(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    type_: Value,
    position: usize,
) -> Stopping<Option<Value>> {
    let Some((_, Some(arguments))) = luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    if position >= arguments.count() as usize {
        return Ok(None);
    }
    Ok(Some(
        check
            .checker
            .rules
            .converting()
            .argument_at(arguments, position as u32)?,
    ))
}
