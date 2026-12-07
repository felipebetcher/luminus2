//! The measure the checker finds where a part calls itself and no list
//! of its binders goes down at every call (`language/values.md`, How it
//! ends): a `loop` or a function written in a body, whose join point is
//! a part of one, or the definitions of the block of a cycle, alone or
//! several.
//!
//! **One walk.** Each definition of the part has one more binder, last,
//! `fuel`, of the type `Accessible(T, less, m)` with three unknowns
//! (below), `m` the measure, of the scope of its other binders. It is a
//! binder the checker makes for itself (`luminus_checker_state`,
//! `enter_own`), no hypothesis of a hole: its unknowns are solved only
//! once the bodies are walked, and a decision in them that read it would
//! wait past every meeting there. Whether
//! its calls go down by a list is known only once its body is walked, and
//! walking a body again with a fuel would bind and count each part twice
//! (`steps.rs` says why no walk is done again). So a call of a definition
//! of the part leaves the fuel out and passes an unknown, kept with where
//! the call stands (`Call`). A comparison of two calls may solve one's to
//! the other's: the measure then solves through it, and two calls at one
//! goal pass one value, since two decided terms of one goal are one
//! (`solve_call`).
//!
//! **A call that waits** (`waits.rs`), and a turn of a server loop that
//! made progress (`servers.rs`), need not go down: it passes the fuel the
//! maker of the column gives at the measure of the values it calls with,
//! and every column and order fits it. Where every call of a part is
//! such a call, the measure is `0`. So a server loop's measure is the
//! pair of the events left and the turns left, the first the rules hold
//! and the second this: a turn that made progress sets the turns left
//! again, and any other makes them go down.
//!
//! **What it waits on.** A decision at a call that reads an unknown not
//! solved yet rules no column out. The measure is searched where the text
//! has its answer taken: a loop's where its paths meet, its entry, its
//! calls and its exits walked (`language/values.md`, The carried type),
//! and a definition's where its cycle ends. Where no column nor order
//! goes down, what a column waited on is pressed there and the search made
//! again, LUS2002 where that fixes nothing (`luminus_checker_tokens`,
//! `stages.rs`, `pressed`, `Boundary`).
//!
//! The fuel and the candidates are in `fuel.rs`, the search for a column
//! or an order in `order.rs`, and the walk again of a definition of the
//! block in `walked_again.rs`.
//!
//! Time: where the lists go down, nothing more; else what `order.rs` and
//! `walked_again.rs` say. Space: one entry for each call.

use crate::termination::order::{decide, fitted, natural, solve_call};
use crate::walk::root::Walking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::context::PushedFrame;
use luminus_checker_tokens::fuel::{Callee, Fuel, Made, Measured};
use luminus_checker_tokens::view::TokensKept;
use luminus_names::names::Place;
use luminus_names::role_table::Role;
use luminus_rules::{Local, Passed, Value};

/// The body of a join point with a fuel begins: its calls are kept from
/// here on, in its fuel, which outlives the function: `given_up` or
/// `ends` pops it after the body.
pub(crate) fn begins(
    check: &mut TokensKept<'_>,
    join: Local,
    position: usize,
    made: Made,
) -> PushedFrame<Fuel> {
    check.fueled(join, position);
    check.push_fuel(Fuel {
        members: vec![Measured::of(Callee::Join(join), position, made)],
        current: 0,
    })
}

/// The body of a join point with a fuel failed: its fuel, which `begins`
/// pushed, is popped with no measure read.
pub(crate) fn given_up(check: &mut TokensKept<'_>, fuel: PushedFrame<Fuel>) -> Stopping<()> {
    check.pop_fuel(fuel)?;
    Ok(())
}

/// The call of a join point in work made last is a turn that waits
/// (`waits.rs`) or one that made progress (`servers.rs`), as `turn`
/// says: its measure need not go down.
pub(crate) fn turn_at_last_call(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    join: Local,
    turn: luminus_checker_tokens::fuel::Turn,
) {
    let inside = check
        .tokens
        .token_frames()
        .iter::<Fuel>()
        .find_map(|(at, fuel)| {
            fuel.members
                .iter()
                .any(|measured| measured.callee == Callee::Join(join))
                .then_some(at)
        });
    let Some(inside) = inside else {
        return;
    };
    check.tokens.change_frame::<Fuel, ()>(inside, move |part| {
        let current = part.current;
        let call = part.members[current].calls.len().checked_sub(1);
        if let Some(call) = call {
            part.members[current].calls[call].turn = turn;
        }
        (
            (),
            Box::new(move |part| {
                if let Some(call) = call
                    && let Some(at) = part.members[current].calls.get_mut(call)
                {
                    at.turn = luminus_checker_tokens::fuel::Turn::Measured;
                }
            }),
        )
    });
}

/// The fuel binder of the function whose body is walked next.
pub(crate) fn binder_entered(check: &mut TokensKept<'_>, local: luminus_rules::Local) {
    check.change_last_frame::<Fuel, ()>(|fuel| {
        let current = fuel.current;
        let before = fuel.members[current].binder.replace(local);
        (
            (),
            Box::new(move |fuel| fuel.members[current].binder = before),
        )
    });
}

/// What a measure is searched for: a loop, or a function or a cycle of
/// them, each ended by the rule of its own section.
#[derive(Clone, Copy)]
pub(crate) enum Recursion {
    Loop,
    Function,
    Cycle,
}

impl Recursion {
    /// The word a message names it by.
    pub(super) fn word(self) -> &'static str {
        match self {
            Recursion::Loop => "loop",
            Recursion::Function => "function",
            Recursion::Cycle => "cycle",
        }
    }

    /// The section whose rule says it ends.
    pub(super) fn section(self) -> &'static str {
        match self {
            Recursion::Loop => "values.md#loop",
            Recursion::Function | Recursion::Cycle => "syntax.md#termination",
        }
    }
}

/// The body of a join point with a fuel is walked: the list its calls go
/// down by, its binders where they do, else the fuel of the measure
/// found (`decide`), and whether a call of it waits (`waits.rs`). `calls`
/// is what each call passes, as the rules read it, and `place` where the
/// loop is written.
// tidy(forces_wait paths_meet): the measure of a loop, decided over its calls, the paths of its
// meeting (`language/values.md`, The carried type)
pub(crate) fn ends(
    check: &mut Walking<'_>,
    fuel: PushedFrame<Fuel>,
    calls: &[Box<[Passed]>],
    place: Place,
    what: Recursion,
) -> Stopping<(Vec<u32>, bool)> {
    let fuel = check.tokens.pop_fuel(fuel)?;
    let measured = &fuel.members[0];
    let waits = measured
        .calls
        .iter()
        .any(|call| call.turn == luminus_checker_tokens::fuel::Turn::Waited);
    let Callee::Join(join) = measured.callee else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let binder = measured.binder.ok_or(luminus_rules::Wrong::malformed())?;
    if let Some(order) = luminus_checker_state::termination::join_order(calls, place) {
        // The list goes down: the fuel is passed as it is.
        let (every, every_type) = super::order::measured(
            &mut check.asking(),
            place,
            Role::EveryNaturalIsAccessible,
            &[],
        )?;
        let zero = natural(check, 0)?;
        fitted(check, measured, every_type, zero)?;
        for call in &measured.calls {
            solve_call(check, call, Value::Local(binder))?;
        }
        check.tokens.fuel_maker(join, every);
        return Ok((order, waits));
    }
    let at = luminus_checker_tokens::stages::Boundary::paths_meet();
    let maker = decide(check, (&fuel, at), place, what)?;
    check.tokens.fuel_maker(join, maker);
    Ok((vec![measured.position as u32], waits))
}
