//! A request whose address waits on a `match`, answered under each
//! constructor of the scrutinee (`language/tokens.md`, An address that is
//! a `match`).
//!
//! **The scrutinee.** The values read for it are the address asked, the
//! address of each token of the former in scope, and the other side of
//! each equation in scope one of those is a side of; the first value a
//! `match` among them waits on whose type has constructors is split, a
//! variable with no value first (`luminus_checker_search`, `cases.rs`, `waited`, the walk proof by
//! cases makes). A scrutinee that is no variable, as a field of a local or
//! of what a call gives, is first bound with no name: a new variable
//! stands for it in the cases (`Scrutinee::read`), as proof by cases takes
//! a value over (`luminus_checker_search`, `cases.rs`, `generalized`).
//!
//! **The cases.** Under each constructor that fits, asked of the rules'
//! probe as proof by cases asks it (`Check::probe`), a token answers where
//! its address is the address asked as the case reads both (`in_case`):
//! each value, what it computes to under the refinement, and the other
//! side of each equation in scope it is a side of, read over the
//! variable, until nothing new comes; two are one by conversion. Else it
//! is compared as the search compares one (`address.rs`, `compare`),
//! where decided equality reads the equations in scope under the
//! refinement of a variable. Exactly one token answers in each case; none
//! is LUS4008 where one is in doubt and LUS4018 otherwise, several
//! LUS4020. Where no case answers, the request is left to the search as
//! it was.
//!
//! **What is written.** A `match` on the scrutinee, bound in front of the
//! statement and opened: each branch gives the tuple of every token some
//! case chose, the one its case chose first, checked at the type asked
//! (cast along what the case proves where the two do not convert), then
//! the others in order. It is the `match` the program would write on that
//! scrutinee (`motives.rs`, `motive_read_off`): a value that is no variable
//! is read in the type asked as the variable of the rule, and each branch
//! has its equation with the constructor, `Equal(e, .C(fields))`, which
//! the cast reads (`language/syntax.md`, The hypotheses of a branch). Each
//! field has the type every case gives it: an argument that is one value
//! in every case is that value, and one that differs is the `match` on
//! the scrutinee of the value in each case, which decided arithmetic reads
//! as an atom. So the first field answers the request, and the others stay
//! in scope for the requests after.
//! Lean's `split` tactic and Agda's `with` rewrite the goal and the
//! hypotheses along the equation of each case and give back one term by
//! cases; Iris's points-to at a conditional location is destructed the
//! same way, `destruct b` then a proof per branch. What is taken from
//! them is that the case analysis is one `match` the checker writes, with
//! the goal read under each case, and nothing new in the rules: the
//! `match` is checked by its rule as any other.
//!
//! Not read yet: a token above the address asked in a case, which would
//! be cut inside the branch; and pieces at the address in one case, which
//! would be joined there and are LUS4020.
//!
//! Time: the walk for the scrutinee, O(the values read); then for each
//! constructor a probe and O(the tokens of the former in scope)
//! comparisons, as a search by address; then, for each field and each
//! argument of its type, at most O(the constructors²) conversions under a
//! probe, and one `match` for an argument that differs. Space: the
//! tokens chosen, one field each, and their arguments in each case.

use crate::call::HowAsked;
use crate::moves::held_local;
use crate::moves::written;
use crate::search::address::Undecided;
use crate::search::address::compare;
use crate::search::address::in_doubt;
use crate::search::errors::no_room;
use crate::search::errors::several;
use crate::search::request::argument_of;
use crate::search::request::candidates;
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::Reading as _;
use luminus_checker_state::checker::Stop;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_unification::token_requests::Asked;
use luminus_checker_unification::token_requests::Held;
use luminus_checker_unification::token_requests::is_open;
use luminus_checker_unification::token_requests::read;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Local;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::Value;
use luminus_rules::ValueForm;
use luminus_rules::{Arm, BranchPart, Expected, Fresh, MatchEnds, OfMatch, SplitStep, Step, Typed};

/// What the cases give a request.
pub(crate) enum Cased {
    /// Nothing waits on a `match`, or no case answers: the search goes on
    /// as it was.
    Not,
    /// The token at the address asked, bound in front.
    Token(Held),
    /// Some case answers and one has no token. Where a case cannot place
    /// a token until an unknown is solved, the cases wait on it
    /// (`Stop::Waits`).
    Missing,
}

/// What the cases split: the value a `match` waits on, which the `match`
/// written is on; the variable the probes refine, the value itself where
/// it is a variable with no value and a new one that stands for it
/// otherwise; its type; and the constructors that fit, by number.
struct Scrutinee {
    value: Value,
    /// The values read at their weak head on the way to it, where it is
    /// no variable (`luminus_checker_search`, `cases.rs`, `Waited`).
    through: Vec<(Value, Value)>,
    variable: Local,
    type_: Value,
    numbers: Vec<luminus_rules::terms::ConstructorNumber>,
}

impl Scrutinee {
    /// A value as a case reads it: over the variable that stands for the
    /// scrutinee, so that the probe of a constructor computes it (as
    /// `luminus_checker_search`, `cases.rs`, `generalized`, reads a hypothesis); as it is where the
    /// scrutinee is that variable, or where it does not occur. O(the
    /// value).
    fn read(&self, check: &mut Tokens<'_, '_>, value: Value) -> Stopping<Value> {
        if self.value == Value::from(self.variable) {
            return Ok(value);
        }
        Ok(check
            .checker
            .rules
            .writing()
            .over_variable(value, self.value, self.variable, &self.through, &[])
            .refused_as_none()?
            .flatten()
            .unwrap_or(value))
    }
}

/// The request for a token at an address answered under each constructor
/// of the variable the address or a token's waits on, among the
/// candidates of the request (`HowAsked::candidate`).
// tidy(waits stop_waits): the wait of the scrutinee passed around the door of a loop's head, and up
pub(crate) fn under_each_case(
    check: &mut Tokens<'_, '_>,
    node: Node,
    type_: Value,
    asked: &Asked,
    at: usize,
    asking: &HowAsked<'_>,
) -> Stopping<Cased> {
    let address = asked.arguments[at];
    let (live, _) = candidates(check, asked.key())?;
    let live: Vec<Held> = live
        .into_iter()
        .filter(|held| asking.candidate(held))
        .collect();
    if live.is_empty() {
        return Ok(Cased::Not);
    }
    // What is split reads the addresses where the step stands: through
    // the door of a loop's head, which keeps a part it rests on. A probe
    // that meets a part not decided refuses as stuck; inside the door
    // that is an answer, so the door keeps the part and reads again.
    let found =
        luminus_checker_unification::heads::where_it_stands(check, |check| {
            match scrutinee(check, address, &live, at) {
                Err(Stop::Waits(on)) => Ok(Err(on)),
                found => found.map(Ok),
            }
        })?;
    let scrutinee = match found {
        Ok(Some(scrutinee)) => scrutinee,
        Ok(None) => return Ok(Cased::Not),
        Err(on) => return Err(luminus_checker_state::checker::waits(on)),
    };
    let addresses: Vec<Value> = live
        .iter()
        .map(|held| argument_of(check, held.type_, at))
        .collect::<Stopping<_>>()?;
    // The token each case chooses: one whose address is the address asked
    // as the case reads both (`in_case`), else as the search compares two
    // addresses, which reads the refinement of a variable.
    let mut chosen = Vec::with_capacity(scrutinee.numbers.len());
    let mut lacking = None;
    for &number in &scrutinee.numbers {
        let found = under(check, &scrutinee, number, |check| {
            let asked_values = in_case(check, &scrutinee, address)?;
            let mut doubt = Undecided::default();
            let mut answering = Vec::new();
            for (index, held) in live.iter().enumerate() {
                let mut one = false;
                for value in in_case(check, &scrutinee, addresses[index])? {
                    for &asked_value in &asked_values {
                        if check
                            .asking()
                            .converts_where_it_stands(value, asked_value)?
                        {
                            one = true;
                        }
                    }
                }
                if !one {
                    let mut same = Vec::new();
                    compare(
                        check,
                        node,
                        asked,
                        (at, address),
                        held.clone(),
                        true,
                        (&mut same, &mut Vec::new(), &mut Vec::new(), &mut Vec::new()),
                        &mut doubt,
                    )?;
                    one = !same.is_empty();
                }
                if one {
                    answering.push(index);
                }
            }
            Ok((answering, doubt))
        })?;
        match found {
            (answering, _) if answering.len() == 1 => chosen.push(answering[0]),
            (answering, _) if answering.len() > 1 => {
                // Asked under each case only where moves are written.
                return Err(several(
                    check.checker,
                    node,
                    true,
                    answering.iter().map(|&index| &live[index]),
                ));
            }
            (_, doubt) => {
                lacking.get_or_insert(doubt);
            }
        }
    }
    if chosen.is_empty() {
        return Ok(Cased::Not);
    }
    if let Some(doubt) = lacking {
        return match doubt {
            Undecided {
                waits: Some(on), ..
            } => Err(luminus_checker_state::checker::waits(on)),
            Undecided { why: Some(why), .. } => Err(in_doubt(check.checker(), node, why)),
            Undecided { why: None, .. } => Ok(Cased::Missing),
        };
    }
    // Every token some case chose, in the order of the scope; in each
    // case the one it chose first, then the others.
    let mut taken: Vec<usize> = chosen.clone();
    taken.sort_unstable();
    taken.dedup();
    let fields: Vec<Vec<usize>> = chosen
        .iter()
        .map(|&first| {
            std::iter::once(first)
                .chain(taken.iter().copied().filter(|&index| index != first))
                .collect()
        })
        .collect();
    // The type of each field.
    let mut types = Vec::with_capacity(taken.len());
    for field in 0..taken.len() {
        let tokens: Vec<&Held> = fields.iter().map(|case| &live[case[field]]).collect();
        let (mut whole, positions) = if field == 0 {
            let open = (0..asked.arguments.len())
                .filter_map(|position| {
                    match is_open(&mut check.asking(), asked.arguments[position]) {
                        Ok(true) => Some(Ok(position)),
                        Ok(false) => None,
                        Err(stop) => Some(Err(stop)),
                    }
                })
                .collect::<Stopping<Vec<_>>>()?;
            (type_, open)
        } else {
            (tokens[0].type_, (0..asked.arguments.len()).collect())
        };
        for position in positions {
            let values = tokens
                .iter()
                .map(|held| argument_of(check, held.type_, position))
                .collect::<Stopping<Vec<_>>>()?;
            let Some(read) = read(&mut check.asking(), whole)? else {
                return Err(luminus_rules::Wrong::malformed().into());
            };
            let of = read.types[position];
            let value = one_value(check, node, &scrutinee, &values, of)?;
            whole = check.typing().replaced(
                whole,
                &[Step::Unfold, Step::Argument(position as u32)],
                value,
            )?;
        }
        types.push(whole);
    }
    let held = written_in_front(check, node, &scrutinee, (&live, &fields), &types)?;
    Ok(Cased::Token(held))
}

/// The first scrutinee of a `match` among the values read whose type has
/// constructors, a variable first (`luminus_checker_search`, `cases.rs`, `waited`): the address
/// asked, the address of each token and the other side of each equation
/// in scope with one of those as a side. None where there is none.
fn scrutinee(
    check: &mut Tokens<'_, '_>,
    address: Value,
    live: &[Held],
    at: usize,
) -> Stopping<Option<Scrutinee>> {
    let mut read = sides(&mut check.asking(), address)?;
    for held in live {
        let theirs = argument_of(check, held.type_, at)?;
        read.extend(sides(&mut check.asking(), theirs)?);
    }
    for waits in luminus_checker_search::cases::waited(&mut check.searching(), &read)? {
        let (value, through, variable, type_) = match waits {
            luminus_checker_search::cases::Waited::Variable(variable) => {
                let type_ = check.checker.rules.local_type(variable);
                (Value::local(variable), Vec::new(), variable, type_)
            }
            // A scrutinee that is no variable is first bound with no name
            // (`language/tokens.md`, An address that is a `match`): a new
            // variable stands for it in the cases.
            luminus_checker_search::cases::Waited::Value { value, through, .. } => {
                match check.checker.rules.converting().matched_type(value)? {
                    Some(type_) => (
                        value,
                        through,
                        check.checker.rules.writing().proof_binder(type_),
                        type_,
                    ),
                    None => continue,
                }
            }
        };
        let Some(count) = check.typing().constructors_split(type_)? else {
            continue;
        };
        let scrutinee = Scrutinee {
            value,
            through,
            variable,
            type_,
            numbers: Vec::new(),
        };
        let mut numbers = Vec::with_capacity(count);
        for number in luminus_rules::terms::ConstructorNumber::each(count) {
            if under_fitting(check, &scrutinee, number, |_| Ok(()))?.is_some() {
                numbers.push(number);
            }
        }
        return Ok(Some(Scrutinee {
            numbers,
            ..scrutinee
        }));
    }
    Ok(None)
}

/// What a value is in the case under the probe: the value, what it
/// computes to there, and, of each, the other side of each equation in
/// scope it is a side of, each read over the variable
/// (`Scrutinee::read`), again until nothing new comes. So the equations that name the
/// scrutinee read the case as decided equality reads the equations of a
/// variable the probe refined. O(the values met, each the equations with
/// a side at its head), the values met at most the sides of the
/// equations in scope and what each computes to.
fn in_case(
    check: &mut Tokens<'_, '_>,
    scrutinee: &Scrutinee,
    value: Value,
) -> Stopping<Vec<Value>> {
    let mut values = vec![scrutinee.read(check, value)?];
    let mut at = 0;
    while at < values.len() {
        let value = values[at];
        at += 1;
        let computed = check.checker.rules.converting().weak_head(value)?;
        let mut met = vec![scrutinee.read(check, computed)?];
        for side in sides(&mut check.asking(), value)?.into_iter().skip(1) {
            met.push(scrutinee.read(check, side)?);
        }
        for new in met {
            let mut seen = false;
            for &old in &values {
                if check.asking().converts_where_it_stands(old, new)? {
                    seen = true;
                    break;
                }
            }
            if !seen {
                values.push(new);
            }
        }
    }
    Ok(values)
}

/// A value and the other side of each equation in scope it is a side
/// of. O(the equations with a side at its head).
fn sides(check: &mut Asking<'_, '_>, value: Value) -> Stopping<Vec<Value>> {
    let mut read = vec![value];
    for (_, type_) in luminus_checker_unification::unify::equations_of_sides(check, (value, value))?
    {
        let Some([_, left, right]) = check.checker.rules.converting().equal_sides(type_)? else {
            continue;
        };
        if check.converts_where_it_stands(left, value)? {
            read.push(right);
        } else if check.converts_where_it_stands(right, value)? {
            read.push(left);
        }
    }
    Ok(read)
}

/// What `ask` answers with the variable refined to the constructor of
/// that number, where it fits.
fn under_fitting<'s, L: crate::view::HoldsTokens<'s>, T>(
    check: &mut L,
    scrutinee: &Scrutinee,
    number: luminus_rules::terms::ConstructorNumber,
    ask: impl FnOnce(&mut L) -> Stopping<T>,
) -> Stopping<Option<T>> {
    let environment = check.checker().rules.writer().environment_now();
    let asked = (
        scrutinee.type_,
        Value::local(scrutinee.variable),
        number,
        environment,
    );
    match luminus_rules::Typing::probing(check, asked, |check, _| check.nested(ask))? {
        Some(answer) => answer.map(Some),
        None => Ok(None),
    }
}

/// What `ask` answers under the constructor of that number, which fits.
fn under<'s, L: crate::view::HoldsTokens<'s>, T>(
    check: &mut L,
    scrutinee: &Scrutinee,
    number: luminus_rules::terms::ConstructorNumber,
    ask: impl FnOnce(&mut L) -> Stopping<T>,
) -> Stopping<T> {
    match under_fitting(check, scrutinee, number, ask)? {
        Some(answer) => Ok(answer),
        None => Err(luminus_rules::Wrong::malformed().into()),
    }
}

/// An argument of type `of` that is `values` in the cases, in order, as
/// one value: the value one case computes it to where it is that in
/// every case, and otherwise the `match` on the variable of each.
fn one_value(
    check: &mut Tokens<'_, '_>,
    node: Node,
    scrutinee: &Scrutinee,
    values: &[Value],
    of: Value,
) -> Stopping<Value> {
    // Whether it is one value reads the values where the step stands,
    // through the door of a loop's head.
    let one = luminus_checker_unification::heads::where_it_stands(check, |check| {
        alike(check, scrutinee, values)
    })?;
    if let Some(one) = one {
        return Ok(one);
    }
    // The `match` stands in a type: its value alone is read.
    luminus_rules::Typing::aside(check, |check| {
        let typed = luminus_rules::Typing::part(check, |check| {
            let motive = check.checker.rules.writing().written_typed(of)?;
            let motive = check.typing().as_expected(&motive)?;
            matched(
                check,
                node,
                scrutinee,
                motive,
                &mut |check, case, expected| {
                    Ok(luminus_checker_unification::unify::written_back(
                        &mut check.asking(),
                        values[case],
                        expected,
                    )?)
                },
            )
        })?;
        let value = check.typing().value(&typed);
        check.typing().given_up(typed);
        Ok(value?)
    })
}

/// The one value `values` are in every case, where they are one: the
/// first as it stands where all convert with it, else the value one case
/// computes it to where every case converts with that. Writes nothing.
fn alike(
    check: &mut Tokens<'_, '_>,
    scrutinee: &Scrutinee,
    values: &[Value],
) -> Stopping<Option<Value>> {
    let mut alike = true;
    for &value in &values[1..] {
        if !check.asking().converts_where_it_stands(value, values[0])? {
            alike = false;
            break;
        }
    }
    if alike {
        return Ok(Some(values[0]));
    }
    for (case, &number) in scrutinee.numbers.iter().enumerate() {
        let candidate = under(check, scrutinee, number, |check| {
            Ok(check.checker.rules.converting().weak_head(values[case])?)
        })?;
        let mut every = true;
        for (other, &number) in scrutinee.numbers.iter().enumerate() {
            let value = values[other];
            if !under(check, scrutinee, number, |check| {
                check.asking().converts_where_it_stands(candidate, value)
            })? {
                every = false;
                break;
            }
        }
        if every {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

/// The tokens each case chose bound in front of the statement in work by
/// a `match` on the variable, opened into one name for each: the first,
/// which answers the request.
// tidy(decides write_in_front): the `match` the search writes where an address waits on one: the
// tokens each case found, bound in front and opened as a call's are
fn written_in_front(
    check: &mut Tokens<'_, '_>,
    node: Node,
    scrutinee: &Scrutinee,
    (live, fields): (&[Held], &[Vec<usize>]),
    types: &[Value],
) -> Stopping<Held> {
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Err(no_room(check.checker, node));
    };
    let count = types.len();
    let made = crate::in_front::write_in_front(check, statement, (), |check, ()| {
        let began = check.checker.rules.counting().began();
        let motive = if count == 1 {
            check.checker.rules.writing().written_typed(types[0])?
        } else {
            luminus_checker_unification::function_drivers::tuple_type_driven(
                check,
                count,
                |check, position, _| {
                    Ok(luminus_rules::BinderPart {
                        name: None,
                        mark: None,
                        constant: false,
                        type_: check
                            .checker
                            .rules
                            .writing()
                            .written_typed(types[position])?,
                    })
                },
                |_, _, _, _| Ok(luminus_rules::DefaultPart::Written),
                |check, _, local| check.checker.scope.enter(None, local),
            )?
        };
        let motive = check.typing().as_expected(&motive)?;
        let typed = luminus_rules::Typing::part_apart(check, |check| {
            luminus_rules::Typing::given_to_name(check, motive.type_(), |check| {
                matched(
                    check,
                    node,
                    scrutinee,
                    motive,
                    &mut |check, case, expected| {
                        let tokens = &fields[case];
                        if count == 1 {
                            let token = written(check, &live[tokens[0]])?;
                            return crate::call::checked::checked(check, node, token, expected);
                        }
                        crate::call::checked::tupled(check, expected, count, |check, parameter| {
                            let token = written(check, &live[tokens[parameter.position]])?;
                            crate::call::checked::checked(check, node, token, parameter.expected)
                        })
                    },
                )
            })
            .map_err(Stop::from)
            .and_then(|typed| typed)
        })?;
        crate::in_front::opened(check, node, began, typed, count)
    })?;
    match made.as_deref() {
        Some([first, ..]) => held_local(&mut check.checker.rules, *first),
        _ => Err(no_room(check.checker, node)),
    }
}

/// The `match` on the variable at `motive`, with a branch for each
/// constructor that fits, whose body `branch` gives at the type of the
/// branch, the case by its place among those that fit. The fields and
/// the hypotheses of a branch are names of the scope while it is walked.
// tidy(as_it_stands): the value of a scrutinee as it was walked: a variable is typed as itself, and
// any other value, an unknown among them, is written back from its type
fn matched<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    scrutinee: &Scrutinee,
    motive: Expected,
    branch: &mut dyn FnMut(&mut L, usize, Expected) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let subject = check.checker().rules.counting().subject();
    let typed = match scrutinee.value.as_it_stands() {
        ValueForm::Local(variable) => check.tokens().typing().variable(Fresh::NEW, variable)?,
        value @ (ValueForm::Sort(..)
        | ValueForm::FunctionType(_)
        | ValueForm::Function(_)
        | ValueForm::Rigid(_)
        | ValueForm::TupleType(_)
        | ValueForm::Tuple(_)
        | ValueForm::Constructed(_)
        | ValueForm::Unknown(_)
        | ValueForm::Neutral(_)
        | ValueForm::Suspended(_)
        | ValueForm::Over(_)
        | ValueForm::Literal(_)) => {
            let of = check
                .tokens()
                .checker
                .rules
                .writing()
                .written_typed(scrutinee.type_)?;
            let of = check.tokens().typing().as_expected(&of)?;
            luminus_checker_unification::unify::written_back(
                &mut check.asking(),
                Value::from(value),
                of,
            )?
        }
    };
    let typed = crate::call::checked::inferred_here(&mut check.tokens().checker.rules, typed)?;
    let asking = check.tokens().typing().eliminate(
        Fresh::NEW,
        typed,
        &subject,
        scrutinee.numbers.clone(),
        false,
    )?;
    // The motive a `match` the program writes on that scrutinee would
    // have: a value that is no variable is read in the type asked as the
    // variable of the rule, so each branch has the type at its
    // constructor, and its hypothesis `Equal(e, .C(fields))` beside.
    let abstracted =
        crate::search::motives::abstracts(check.checker(), scrutinee.value, scrutinee.type_)?;
    let motive = crate::search::motives::motive_read_off(
        &mut check.tokens(),
        motive,
        scrutinee.value,
        asking.inside(),
        abstracted,
    )?;
    let mut step: SplitStep<OfMatch> = asking.answer(&mut check.tokens().typing(), motive)?;
    loop {
        let next = match step {
            SplitStep::AsksHypothesis(asking) => {
                let stated = crate::search::motives::stated(
                    &mut check.tokens(),
                    node,
                    &asking.hypothesis(),
                )?;
                asking.answer(&mut check.tokens().typing(), stated)
            }
            SplitStep::AsksBranch(mut asking) => {
                let depth = check.checker().scope.entries().len();
                let offer = asking.offer(&check.tokens().typing())?;
                let Arm::Constructor(number) = offer.arm else {
                    return Err(luminus_rules::Wrong::malformed().into());
                };
                let names = vec![None; offer.fields.len()];
                let expected = offer.expected;
                let bound: Vec<luminus_rules::Local> = offer
                    .fields
                    .iter()
                    .chain(offer.hypotheses)
                    .copied()
                    .collect();
                for local in bound {
                    check.checker().scope.enter(None, local);
                }
                let case = scrutinee
                    .numbers
                    .iter()
                    .position(|&fits| fits == number)
                    .ok_or(luminus_rules::Wrong::malformed())?;
                let body = check.nested(|check| branch(check, case, expected));
                check.checker().scope.leave(depth);
                asking.answer(
                    &mut check.tokens().typing(),
                    BranchPart { names, body: body? },
                )
            }
            SplitStep::Waits(waiting) => {
                luminus_checker_unification::unify::answered(&mut check.asking(), *waiting)?
            }
            SplitStep::Ends(ends) => {
                return match ends {
                    MatchEnds::Typed(typed) => Ok(typed),
                    // A variant of no quotient owes no proof.
                    MatchEnds::AsksBranchAt(_) | MatchEnds::AsksRespects(_) => {
                        Err(luminus_rules::Wrong::malformed().into())
                    }
                };
            }
        };
        step = next?;
    }
}
