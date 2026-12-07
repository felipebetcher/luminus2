//! **The measure.** Once the bodies are walked, a column is tried at a
//! time: one candidate for each definition, and for a cycle each rank
//! (Lean's `MutualMeasure.func`: `1` for the definition ranked, `0` for
//! the others). Each definition's fuel's type is fitted to the maker at
//! its measure, and at each call, back where it stood and under its
//! refinement, `m' < m` is decided as a hole from the hypotheses there,
//! and the call passes `fuel.below(m', hole)`. The first column decided at
//! every call is kept. Else an order of columns is chosen greedily from
//! the table of what each call does (`order`, after Lean's `GuessLex`),
//! and the fuel is nested pairs of the measures. Else LUS5005, with what
//! was tried and the counterexample of the column decided at the most
//! calls. A join point called from outside its body passes the maker of
//! its fuel at the values it calls with (`entry`). This is the
//! well-founded recursion of Lean (`Lean.Stopping.WF`): the body over a fuel,
//! the decreasing proof at each call, the function called once with the
//! fuel of its measure.
//!
//! Time: for C columns and K calls, at most C · K decisions for the
//! columns, and a decision for each call and each pair of choices it
//! meets for the order; the columns at most `MOST_COLUMNS`. Space: one
//! entry for each call, and the table.

use crate::termination::measure::Recursion;
use crate::walk::root::Walking;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::answer::Quietly;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::waited::{AnswerOrWait, Waited};
use luminus_checker_tokens::call::fuel::{Call, Fuel, Measured, measure_of, type_argument};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::names::Place;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::terms::{Read as _, Unknown};
use luminus_rules::{Budget, Local, Value};

/// What a definition of a part takes as its measure in one column of an
/// order: one of its candidates, or the part's rank, `1` for the one
/// ranked and `0` for every other, which goes down from that one to
/// another and stays among the others (Lean's `MutualMeasure.func`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Choice {
    Candidate(usize),
    Rank(usize),
}

/// The columns a part is tried at, one choice for each definition, at
/// most this many: past it the search stops, and says so (a limit only
/// refuses). Across a cycle the choice is NP-complete (Bulwahn, Krauss
/// and Nipkow, TPHOLs 2007, 4.3); Lean stops at 32 combinations.
// tidy(constant): a bound: the columns of candidates a part's measure is searched among, one choice
// a definition; past it the search stops and says so (LUS9002)
const MOST_COLUMNS: usize = 64;

/// The measure of a part, found and written: each call of it passes
/// `fuel.below(m', smaller)` with `smaller` decided where the call
/// stands, and the answer is the maker of the entry's fuel. First a
/// column decided at every call, each column tried in order; else an
/// order of columns chosen greedily from the table of what each call
/// does under each (`order`). Else LUS5005, with what was tried and the
/// counterexample of the column decided at the most calls, or the limit
/// a search stopped at. Time: for C columns and K calls, C · K decisions
/// for the first, and the table's for the order. Space: the table.
///
/// It is decided where the text has its answer taken (`at`): the measure
/// of a loop where its paths meet, once its entry, its calls and its
/// exits are walked (`language/values.md`, The carried type: they are one
/// meeting); that of a definition where it ends, once its cycle is
/// walked. So what a column waits on is pressed there, and LUS2002 where
/// that fixes nothing.
pub(super) fn decide(
    check: &mut Walking<'_>,
    (part, at): (&Fuel, luminus_checker_tokens::waits::stages::Boundary),
    place: Place,
    what: Recursion,
) -> Stopping<Value> {
    luminus_checker_tokens::waits::stages::pressed(check, at, |check| {
        decided(check, part, place, what)
    })
}

/// One search of `decide`: the maker of the entry's fuel, or, where no
/// column nor order goes down and a column read an unknown not solved
/// yet, that unknown, which `decide` presses: the measure is searched
/// where its part ends, and nothing holds the search until later.
// tidy(waits carried): passes: the first wait passes up where no column goes down; one that goes
// down answers for good
fn decided(check: &mut Walking<'_>, part: &Fuel, place: Place, what: Recursion) -> Stopping<Value> {
    let (every, every_type) = measured(
        &mut check.asking(),
        place,
        Role::EveryNaturalIsAccessible,
        &[],
    )?;
    // Where every call waits or made progress, any measure does: `0`.
    let waiting = |measured: &Measured| measured.calls.iter().all(Call::free);
    if part.members.iter().all(waiting) {
        let zero = natural(check, 0)?;
        let measures = vec![zero; part.members.len()];
        if let Down::Every = goes_down(check, part, (every, every_type), &measures)? {
            return Ok(every);
        }
    }
    let Some(columns) = columns(part) else {
        return Err(check.checker.error_found_by(
            Code::BudgetPassed,
            "errors.md#limits",
            place,
            luminus_checker_state::checker::passed(
                &format!(
                    "the search for a measure of this {} among {MOST_COLUMNS} columns of its candidates",
                    what.word()
                ),
                Budget::Operations,
            ),
        ));
    };
    let mut best: Option<(usize, String, String)> = None;
    let mut stopped = None;
    let mut waited = None;
    for column in &columns {
        use luminus_checker_state::checker::Tried;
        let tried = luminus_checker_state::checker::attempt(check, |check| {
            let measures = measures(check, part, column)?;
            Ok(
                match goes_down(check, part, (every, every_type), &measures)? {
                    Down::Every => Tried::Kept(()),
                    down @ (Down::Until { .. } | Down::Stopped(_) | Down::Waits(_)) => {
                        Tried::GivenUp(down)
                    }
                },
            )
        })?;
        match tried {
            Tried::Kept(()) | Tried::GivenUp(Down::Every) => return Ok(every),
            Tried::GivenUp(Down::Until { decided, fails }) => {
                if best.as_ref().is_none_or(|(most, ..)| decided > *most) {
                    best = Some((decided, column_text(part, column), fails));
                }
            }
            Tried::GivenUp(Down::Stopped(budget)) => {
                stopped = stopped.or(Some((column_text(part, column), budget)));
            }
            Tried::GivenUp(Down::Waits(on)) => {
                waited = waited.or(Some(on));
            }
        }
    }
    // Else an order of the columns, the first counting most.
    if let Some(maker) = order(check, part, &columns, (every, every_type), place)? {
        return Ok(maker);
    }
    // A candidate a limit kept undecided is not ruled out.
    if let Some((measure, budget)) = stopped {
        let what = format!(
            "the search for whether `{measure}` goes down at each call, where no other measure goes down,"
        );
        return Err(check.checker.error_found_by(
            Code::BudgetPassed,
            "errors.md#limits",
            place,
            luminus_checker_state::checker::passed(&what, budget),
        ));
    }
    // A column that read an unknown not solved yet is not ruled out
    // either: what it waited on is pressed, and the search made again.
    if let Some(on) = waited {
        return Err(luminus_checker_state::checker::waits(on));
    }
    let tried: Vec<String> = part
        .members
        .iter()
        .flat_map(|measured| measured.candidates.iter())
        .map(|candidate| format!("`{}`", candidate.text))
        .collect();
    let tried = match tried.is_empty() {
        true => "no measure is read of its binders".to_string(),
        false => format!("tried {}", tried.join(", ")),
    };
    let mut best = match best {
        Some((_, text, fails)) => format!(" `{text}` does not go down at a call{fails};"),
        None => String::new(),
    };
    // A turn that made progress where the thread is not shown to owe
    // nothing is no turn of a server loop (`servers.rs`).
    let owes = part
        .members
        .iter()
        .flat_map(|measured| measured.calls.iter())
        .any(|call| call.turn == luminus_checker_tokens::call::fuel::Turn::Owes);
    if owes {
        best.push_str(" a turn does an observable event, but the loop does not carry the `Obligations` of its thread with nothing owed, so it is no server loop: state `Obligations(thread, .Nil)` as an invariant where the thread owes nothing at each call;");
    }
    Err(check.checker.error_found_by(
        Code::CannotProveItEnds,
        what.section(),
        place,
        Message::new(
            "cannot prove that this {what} ends: no list of its binders goes down at every call, and no measure the checker reads, nor an order of them, is shown to ({tried});{best} write a `fuel`, or `unbounded`",
        )
        .with("what", Named::Text(what.word().to_owned()))
        .with("tried", Named::Text(tried))
        .with("best", Named::Text(best)),
    ))
}

/// Every column of a part, in order: each definition's candidates, and
/// for a cycle each rank; none past `MOST_COLUMNS`.
fn columns(part: &Fuel) -> Option<Vec<Vec<Choice>>> {
    let count = part.members.len();
    let mut columns: Vec<Vec<Choice>> = vec![Vec::new()];
    for measured in &part.members {
        let mut choices: Vec<Choice> = (0..measured.candidates.len())
            .map(Choice::Candidate)
            .collect();
        if count > 1 {
            choices.extend((0..count).map(Choice::Rank));
        }
        let mut next = Vec::with_capacity(columns.len() * choices.len());
        for column in &columns {
            for &choice in &choices {
                let mut longer = column.clone();
                longer.push(choice);
                next.push(longer);
            }
        }
        if next.len() > MOST_COLUMNS {
            return None;
        }
        columns = next;
    }
    // A rank alone is the same for each definition, or no measure.
    columns.retain(|column| {
        let ranks: Vec<usize> = column
            .iter()
            .filter_map(|choice| match choice {
                Choice::Rank(of) => Some(*of),
                Choice::Candidate(_) => None,
            })
            .collect();
        ranks.is_empty() || (ranks.len() == column.len() && ranks.iter().all(|of| *of == ranks[0]))
    });
    Some(columns)
}

/// How a reader would write a column.
fn column_text(part: &Fuel, column: &[Choice]) -> String {
    let texts: Vec<String> = column
        .iter()
        .zip(&part.members)
        .map(|(choice, measured)| match choice {
            Choice::Candidate(at) => measured.candidates[*at].text.clone(),
            Choice::Rank(_) => "the rank in the cycle".to_string(),
        })
        .collect();
    texts.join(", ")
}

/// The measure of each definition of a part in a column.
fn measures(check: &mut Walking<'_>, part: &Fuel, column: &[Choice]) -> Stopping<Vec<Value>> {
    (0..column.len())
        .map(|at| measures_of(check, part, column, at))
        .collect()
}

/// Whether a measure goes down at every call. Its wait is no
/// `Stop::Waits`: a column that waits is not ruled out, and every column
/// is weighed before the measure waits, as every candidate is tried
/// (`language/values.md`, How it ends); `decide` presses what it waits on
/// where the text has the measure decided.
// tidy(keeps_wait): a column of the measure that waits is not ruled out: every column is weighed
// before the measure waits, as every candidate is tried (`language/values.md`, How it ends);
// `decide` presses it at its boundary
enum Down {
    Every,
    /// It went down at the first `decided` calls and not at the next,
    /// under the values `fails` shows.
    Until {
        decided: usize,
        fails: String,
    },
    /// The search for whether it goes down at a call spent this budget.
    Stopped(Budget),
    /// Whether it goes down at a call reads that unknown, not solved
    /// yet: not decided there, and not refuted either.
    Waits(Unknown),
}

/// Holds no value of the region: it may leave an attempt given up.
// tidy(decides leaves_for): `Down` and `Step`, a measure's verdicts: no value
impl luminus_checker_state::checker::Leaves for Down {}

/// What a column does at a call where it does not go down. Its wait is a
/// column's, weighed as `Down`'s is.
// tidy(keeps_wait): as `Down`: what one call does under a column
enum NotBelow {
    /// It fails, under the values shown.
    Fails(String),
    /// The search spent this budget.
    Stopped(Budget),
    /// It reads that unknown, not solved yet.
    Waits(Unknown),
}

/// Each definition's measure is the one given, its fuel's type what
/// `maker` gives at it, and each call passes `fuel.below(m', smaller)`,
/// `smaller` decided where the call stands, until one is not; a call
/// that waits passes what `maker` gives at `m'` (`waits.rs`).
// tidy(waits carried): passes: a measure that waits passes up as the order's wait
fn goes_down(
    check: &mut Walking<'_>,
    part: &Fuel,
    (maker, maker_type): (Value, Value),
    measures: &[Value],
) -> Stopping<Down> {
    for (measured, measure) in part.members.iter().zip(measures) {
        fitted(check, measured, maker_type, *measure)?;
    }
    let mut decided = 0;
    for measured in &part.members {
        let binder = measured.binder.ok_or(luminus_rules::Wrong::malformed())?;
        for call in measured.calls.iter().filter(|call| call.free()) {
            luminus_checker_state::checker::where_entry_stands(
                check,
                (call.fuel, luminus_checker_state::checker::Parts::Apart),
                |check| waited(check, maker, call),
            )??;
            decided += 1;
        }
        for call in measured.calls.iter().filter(|call| !call.free()) {
            let below = luminus_checker_state::checker::where_entry_stands(
                check,
                (call.fuel, luminus_checker_state::checker::Parts::Apart),
                |check| below(check, binder, call),
            )??;
            match below {
                Ok(()) => decided += 1,
                Err(NotBelow::Fails(fails)) => return Ok(Down::Until { decided, fails }),
                Err(NotBelow::Stopped(budget)) => return Ok(Down::Stopped(budget)),
                Err(NotBelow::Waits(on)) => return Ok(Down::Waits(on)),
            }
        }
    }
    Ok(Down::Every)
}

/// At a call that waits, where it stood: the fuel `maker` gives at the
/// measure of the values it calls with.
fn waited(check: &mut Walking<'_>, maker: Value, call: &Call) -> Stopping<()> {
    let Some(asked) = check.checker.rules.converting().entry_type(call.fuel) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let measure = measure_of(&mut check.asking(), asked)?;
    let passed = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Value(maker),
        &[measure],
    )?
    .0;
    solve_call(check, call, passed)
}

/// At a call, where it stood: `m' < m` decided, and the call's fuel
/// `fuel.below(m', smaller)`; the values the goal fails under otherwise,
/// and none where the search spent its budget.
// tidy(decides quietly): the measure going down at a call, where the call stands
// tidy(waits carried): passes: a comparison of measures that waits passes up as `NotBelow`
fn below(check: &mut Walking<'_>, binder: Local, call: &Call) -> Stopping<Result<(), NotBelow>> {
    let Some(asked) = check.checker.rules.converting().entry_type(call.fuel) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let smaller_measure = measure_of(&mut check.asking(), asked)?;
    let fuel = Value::local(binder);
    let fuel_type = check.checker.rules.local_type(binder);
    let Some((fields, _)) =
        luminus_checker_report::printer::field_signs(&mut check.checker, fuel_type)?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(telescope) = fields.telescope else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let below_type = check.checker.rules.converting().parameter(&telescope)?;
    let mut binders = check.checker.rules.converting().telescope(below_type)?;
    luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut binders, smaller_measure)?;
    let goal = check.checker.rules.converting().parameter(&binders)?;
    // The measure is searched where its part ends, and nothing holds the
    // search until later: a column whose decision waits is kept as one
    // not ruled out, and `decide` presses what it waits on.
    let (answer, _, typed) = match Waited::keeping(luminus_checker_search::driver::hole_quietly(
        &mut check.searching(),
        goal,
        call.at,
        None,
    ))? {
        AnswerOrWait::Answer(answer) => answer,
        AnswerOrWait::Waits(on) => return Ok(Err(NotBelow::Waits(on))),
    };
    match answer {
        Quietly::Proved(()) => {}
        Quietly::Refuted(refutation) => {
            return Ok(Err(NotBelow::Fails(
                refutation.values(check.searching().checker),
            )));
        }
        Quietly::NoAnswer => return Ok(Err(NotBelow::Fails(String::new()))),
        Quietly::Stopped(budget) => return Ok(Err(NotBelow::Stopped(budget))),
    }
    let smaller = check.typing().value(&typed)?;
    let passed = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Field(fuel, 0),
        &[smaller_measure, smaller],
    )?
    .0;
    solve_call(check, call, passed)?;
    Ok(Ok(()))
}

/// Solves the unknowns of the fuel's type, `Accessible(T, less, m)`, to
/// what a maker of fuels gives at `measure`, by comparing the two types
/// in the scope of the join point's type, where the three were made: one
/// may have been solved since to an unknown of that scope
/// (`luminus_rules`, `quote.rs`, `restrict`), which the comparison
/// solves through.
// tidy(decides unify_fit): the fuel's type solved to the type of what the entry passes: three
// unknowns the fit solves, some through the unknowns quote made of them
pub(super) fn fitted(
    check: &mut Walking<'_>,
    fuel: &Measured,
    maker_type: Value,
    measure: Value,
) -> Stopping<()> {
    let given = made_at(&mut check.asking(), maker_type, measure)?;
    match luminus_checker_asking::unify::fit(&mut check.asking(), given, fuel.fuel_type) {
        Ok(()) => Ok(crate::walk::steps::drain(check)?),
        Err(refusal) => Err(refusal.into()),
    }
}

/// The type of what a maker of fuels gives at a measure:
/// `Accessible(T, less, m)`.
fn made_at(check: &mut Asking<'_, '_>, maker_type: Value, measure: Value) -> Stopping<Value> {
    let mut telescope = check.checker.rules.converting().telescope(maker_type)?;
    luminus_checker_asking::unify::give_fitted(check, &mut telescope, measure)?;
    Ok(check.checker.rules.converting().result(&telescope)?)
}

/// What a measure does at a call: goes down, stays the same by
/// computation, or neither.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Step {
    Down,
    Stays,
    Other,
}

/// Holds no value of the region: it may leave an attempt given up.
// tidy(decides leaves_for): `Down` and `Step`, a measure's verdicts: no value
impl luminus_checker_state::checker::Leaves for Step {}

/// An order of columns, the first counting most, by which every call
/// goes down: at each call one goes down and each before it stays the
/// same (`language/values.md`, How it ends). What each call does under
/// each pair of choices, its caller's and its callee's, is decided once
/// and kept; then the order is chosen greedily, as Lean's `GuessLex`
/// does (`Lean/Stopping/PreDefinition/WF/GuessLex.lean`, after Bulwahn,
/// Krauss and Nipkow, "Finding lexicographic orders for termination
/// proofs in Isabelle/HOL", TPHOLs 2007): a column where every call left
/// goes down or stays and one goes down is taken, and the calls where it
/// goes down are left out; for each choice of one candidate a definition,
/// where any order exists this finds one (their Lemma 2). The fuel is
/// then nested pairs of the chosen measures, `natural_first_pairs_are_accessible`
/// over each, and each call passes `fuel.below` with its
/// `Lexicographic` decided. The maker of the entry's fuel where one is
/// found. Time: a decision for each call and each pair of choices it
/// meets, then the columns for each step of the order. Space: those
/// steps.
fn order(
    check: &mut Walking<'_>,
    part: &Fuel,
    columns: &[Vec<Choice>],
    every: (Value, Value),
    place: Place,
) -> Stopping<Option<Value>> {
    // A call that waits goes down by any order (`goes_down`).
    let calls: Vec<(usize, &Call)> = part
        .members
        .iter()
        .enumerate()
        .flat_map(|(caller, measured)| {
            measured
                .calls
                .iter()
                .filter(|call| !call.free())
                .map(move |call| (caller, call))
        })
        .collect();
    if columns.len() < 2 || calls.is_empty() {
        return Ok(None);
    }
    let mut table: luminus_structures::Map<(usize, Choice, Choice), Step> =
        luminus_structures::Map::default();
    let mut step_of = |check: &mut Walking<'_>, call: usize, column: &[Choice]| -> Stopping<Step> {
        let (caller, at) = calls[call];
        let key = (call, column[caller], column[at.callee]);
        if let Some(step) = table.get(&key) {
            return Ok(*step);
        }
        // What a column does at a call is read and taken back. A step that
        // waits on an unknown the attempt made reads the column's own
        // measure, and is no step; one that waits on an older one passes
        // up, and `decide` presses it.
        let made = luminus_checker_state::checker::unknowns(&mut check.checker).made();
        let tried = luminus_checker_state::checker::attempt(check, |check| {
            Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp(
                steps_at(check, part, (caller, at), column),
            ))
        })?;
        let step = match tried {
            luminus_checker_state::checker::Tried::GivenUp(step) => {
                step.none_where_made_since(made)?.unwrap_or(Step::Other)
            }
            luminus_checker_state::checker::Tried::Kept(()) => Step::Other,
        };
        table.insert(key, step);
        Ok(step)
    };
    let mut left: Vec<usize> = (0..calls.len()).collect();
    let mut chosen: Vec<&Vec<Choice>> = Vec::new();
    while !left.is_empty() {
        let mut next = None;
        for column in columns {
            if chosen.contains(&column) {
                continue;
            }
            let mut fits = true;
            let mut down = false;
            for &call in &left {
                match step_of(check, call, column)? {
                    Step::Down => down = true,
                    Step::Stays => {}
                    Step::Other => {
                        fits = false;
                        break;
                    }
                }
            }
            if fits && down {
                next = Some(column);
                break;
            }
        }
        let Some(next) = next else {
            return Ok(None);
        };
        chosen.push(next);
        let mut kept = Vec::with_capacity(left.len());
        for call in left {
            if step_of(check, call, next)? != Step::Down {
                kept.push(call);
            }
        }
        left = kept;
    }
    if chosen.len() < 2 {
        return Ok(None);
    }
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        Ok(match ordered(check, part, &chosen, every, place)? {
            Some(maker) => Tried::Kept(maker),
            None => Tried::GivenUp(()),
        })
    })?;
    Ok(match tried {
        Tried::Kept(maker) => Some(maker),
        Tried::GivenUp(()) => None,
    })
}

/// What a column does at a call, with the fuel of it alone: the caller's
/// measure and the callee's fitted, then the step where the call stands.
fn steps_at(
    check: &mut Walking<'_>,
    part: &Fuel,
    (caller, call): (usize, &Call),
    column: &[Choice],
) -> Stopping<Step> {
    let (_, every_type) = measured(
        &mut check.asking(),
        call.at,
        Role::EveryNaturalIsAccessible,
        &[],
    )?;
    let measures = measures(check, part, column)?;
    let measured = &part.members[caller];
    fitted(check, measured, every_type, measures[caller])?;
    if call.callee != caller {
        fitted(
            check,
            &part.members[call.callee],
            every_type,
            measures[call.callee],
        )?;
    }
    // The measure at the head of the body, over the binders of the
    // caller, as the call's is over what it passes.
    let binder = measured.binder.ok_or(luminus_rules::Wrong::malformed())?;
    let fuel_type = check.checker.rules.local_type(binder);
    let measure = measure_of(&mut check.asking(), fuel_type)?;
    luminus_checker_state::checker::where_entry_stands(
        check,
        (call.fuel, luminus_checker_state::checker::Parts::Apart),
        |check| step_at(&mut check.searching(), binder, call, measure),
    )?
}

/// What the measure does at a call, where it stands: it stays where the
/// measure there converts with the measure at the head, and goes down
/// where `m' < m` is decided. Where that waits, the wait passes up, to
/// where the measure is decided (`decide`).
// tidy(decides quietly): what the measure does at a call, where the call stands
// tidy(decides quietly_stopped): a measure not shown smaller in one order is asked in another; a
// measure found is proved
fn step_at(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    binder: Local,
    call: &Call,
    measure: Value,
) -> Stopping<Step> {
    let Some(asked) = check.checker.rules.converting().entry_type(call.fuel) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let smaller_measure = measure_of(&mut check.asking(), asked)?;
    if check
        .asking()
        .converts_where_it_stands(smaller_measure, measure)?
    {
        return Ok(Step::Stays);
    }
    let goal = below_goal(&mut check.asking(), binder, smaller_measure)?;
    Ok(
        match Waited::keeping(luminus_checker_search::driver::hole_quietly(
            &mut check.searching(),
            goal,
            call.at,
            None,
        )) {
            Ok(AnswerOrWait::Answer((Quietly::Proved(()), _, _))) => Step::Down,
            Ok(AnswerOrWait::Answer((
                Quietly::Refuted(_) | Quietly::Stopped(_) | Quietly::NoAnswer,
                _,
                _,
            ))) => Step::Other,
            Ok(AnswerOrWait::Waits(on)) => return Err(luminus_checker_state::checker::waits(on)),
            Err(ended) => return Err(ended.into()),
        },
    )
}

/// The goal of `fuel.below` at a smaller measure: `less(m', m)`.
fn below_goal(
    check: &mut Asking<'_, '_>,
    binder: Local,
    smaller_measure: Value,
) -> Stopping<Value> {
    let fuel_type = check.checker.rules.local_type(binder);
    let Some((fields, _)) = luminus_checker_report::printer::field_signs(check.checker, fuel_type)?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(telescope) = fields.telescope else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let below_type = check.checker.rules.converting().parameter(&telescope)?;
    let mut binders = check.checker.rules.converting().telescope(below_type)?;
    luminus_checker_asking::unify::give_fitted(check, &mut binders, smaller_measure)?;
    Ok(check.checker.rules.converting().parameter(&binders)?)
}

/// The fuel of an order of columns, nested pairs from the last: the last
/// a `Natural` with `every_natural_is_accessible`, and each before it
/// `natural_first_pairs_are_accessible` over the rest, its `Objective`
/// decided. Each definition's measure is the tuple of its choices, made
/// where its fuel's type is, so that its unknowns may be solved to it.
/// Its maker where every call goes down by it.
// tidy(waits carried): answers now: a nested fuel that waits gives no order here; the solution of
// what it waits on could
fn ordered(
    check: &mut Walking<'_>,
    part: &Fuel,
    chosen: &[&Vec<Choice>],
    (every, every_type): (Value, Value),
    place: Place,
) -> Stopping<Option<Value>> {
    let mut maker = None;
    let mut measures = Vec::with_capacity(part.members.len());
    for (at, measured) in part.members.iter().enumerate() {
        let mut values = Vec::with_capacity(chosen.len());
        for column in chosen {
            values.push(measures_of(check, part, column, at)?);
        }
        let Some((&last, before)) = values.split_last() else {
            return Ok(None);
        };
        let built = luminus_checker_state::checker::where_entry_stands(
            check,
            (measured.scope, luminus_checker_state::checker::Parts::Apart),
            |check| {
                nested_fuel(
                    &mut check.searching(),
                    (every, every_type),
                    last,
                    before,
                    place,
                )
            },
        )??;
        let Some((made, made_type, measure)) = built else {
            return Ok(None);
        };
        maker.get_or_insert((made, made_type));
        measures.push(measure);
    }
    let Some((maker, maker_type)) = maker else {
        return Ok(None);
    };
    Ok(
        match goes_down(check, part, (maker, maker_type), &measures)? {
            Down::Every => Some(maker),
            Down::Until { .. } | Down::Stopped(_) | Down::Waits(_) => None,
        },
    )
}

/// The measure of one definition of a part in a column.
fn measures_of(
    check: &mut Walking<'_>,
    part: &Fuel,
    column: &[Choice],
    at: usize,
) -> Stopping<Value> {
    Ok(match column[at] {
        Choice::Candidate(candidate) => part.members[at].candidates[candidate].value,
        Choice::Rank(of) => natural(check, u32::from(of == at))?,
    })
}

/// The maker of the fuel of nested pairs, its type, and the measure.
type NestedFuel = (Value, Value, Value);

/// The maker of the fuel of nested pairs, its type, and the measure, from
/// the last measure out.
// tidy(decides quietly_stopped): a fuel whose rest is not shown objective is not taken: the
// definition is measured otherwise, or refused for that
// tidy(decides quietly): that the measure of an order is objective
fn nested_fuel(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    (every, every_type): (Value, Value),
    last: Value,
    before: &[Value],
    place: Place,
) -> Stopping<Option<NestedFuel>> {
    let (mut maker, mut maker_type, mut measure) = (every, every_type, last);
    for &value in before.iter().rev() {
        let made = made_at(&mut check.asking(), maker_type, measure)?;
        let made = check.checker.rules.converting().weak_head(made)?;
        let (Some(rest_type), Some(rest_less)) = (
            type_argument(&mut check.asking(), made, 0)?,
            type_argument(&mut check.asking(), made, 1)?,
        ) else {
            return Ok(None);
        };
        let (goal, _) = measured(&mut check.asking(), place, Role::Objective, &[rest_type])?;
        let (answer, hole, typed) = luminus_checker_search::driver::hole_quietly(
            &mut check.searching(),
            goal,
            place,
            None,
        )?;
        match answer {
            Quietly::Proved(()) => {}
            Quietly::Refuted(_) | Quietly::Stopped(_) | Quietly::NoAnswer => {
                check.typing().give_up_entry(hole)?;
                return Ok(None);
            }
        }
        let objective = check.typing().value(&typed)?;
        let (pairs, pairs_type) = measured(
            &mut check.asking(),
            place,
            Role::NaturalFirstPairsAreAccessible,
            &[rest_type, rest_less, maker, objective],
        )?;
        let pairs_telescope = check.checker.rules.converting().telescope(pairs_type)?;
        let measure_type = check
            .checker
            .rules
            .converting()
            .parameter(&pairs_telescope)?;
        measure = luminus_checker_asking::unify::tuple_at(
            &mut check.asking(),
            measure_type,
            &[value, measure],
        )?;
        (maker, maker_type) = (pairs, pairs_type);
    }
    Ok(Some((maker, maker_type, measure)))
}

/// A closed `Natural`.
pub(super) fn natural(check: &mut Walking<'_>, number: u32) -> Stopping<Value> {
    // Read where the library gives a fuel, whose row names `Natural`.
    let natural = check
        .checker
        .members
        .proved(Role::Natural, Role::EveryNaturalIsAccessible)?;
    let natural = luminus_checker_asking::library::applied(&mut check.asking(), natural, &[])?;
    let written = check.checker.rules.writing().written_typed(natural)?;
    let expected = check.typing().as_expected(&written)?;
    let magnitude: &[u32] = if number == 0 { &[] } else { &[number] };
    let typed = check
        .typing()
        .number(luminus_rules::Fresh::NEW, expected, false, magnitude)?;
    Ok(check.typing().value(&typed)?)
}

/// What a call passes for its fuel is `value`: its unknown is solved to
/// it, or, where a comparison solved that unknown to another call's
/// first, the two are compared, which solves the other's.
pub(super) fn solve_call(check: &mut Walking<'_>, call: &Call, value: Value) -> Stopping<()> {
    if check.checker.rules.writer().solution(call.fuel).is_none() {
        return solve(check, call.fuel, value);
    }
    luminus_checker_asking::unify::fits_or_waits(&mut check.asking(), call.passed, value)?;
    Ok(crate::walk::steps::drain(check)?)
}

fn solve(check: &mut Walking<'_>, unknown: Unknown, value: Value) -> Stopping<()> {
    check
        .checker
        .rules
        .writing()
        .solve_to(unknown, value, None)?
        .map_err(Stop::from)?;
    Ok(crate::walk::steps::drain(check)?)
}

/// A role a measure of termination reads, applied, with its type
/// (LUS1004 at `at` where the run plays it not).
pub(super) fn measured(
    check: &mut Asking<'_, '_>,
    at: Place,
    role: Role,
    arguments: &[Value],
) -> Stopping<(Value, Value)> {
    let played = check.checker.needed(role, at, "a measure of termination")?;
    luminus_checker_asking::library::applied_typed(check, played, arguments)
}
