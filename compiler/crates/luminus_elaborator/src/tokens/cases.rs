//! A request whose address waits on a `match`, answered under each
//! constructor of the scrutinee (`language/tokens.md`, An address that is
//! a `match`).
//!
//! **The scrutinee.** The values read for it are the address asked, the
//! address of each token of the former in scope, and the other side of
//! each equation in scope one of those is a side of; the first value a
//! `match` among them waits on whose type has constructors is split, a
//! variable with no value first (`cases.rs`, `waited`, the walk proof by
//! cases makes). A scrutinee that is no variable, as a field of a local or
//! of what a call gives, is first bound with no name: a new variable
//! stands for it in the cases (`Scrutinee::read`), as proof by cases takes
//! a value over (`cases.rs`, `generalized`).
//!
//! **The cases.** Under each constructor that fits, asked of the kernel's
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
//! scrutinee (`rows.rs`, `motive_read_off`): a value that is no variable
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
//! the goal read under each case, and nothing new in the kernel: the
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

use luminus_kernel::{
    Arm, BranchPart, Expected, Fresh, MatchEnds, OfMatch, SplitStep, Step, Typed,
};

use super::*;

/// What the cases give a request.
pub(super) enum Cased {
    /// Nothing waits on a `match`, or no case answers: the search goes on
    /// as it was.
    Not,
    /// The token at the address asked, bound in front.
    Token(Held),
    /// Some case answers and one has no token.
    Missing,
}

/// What the cases split: the value a `match` waits on, which the `match`
/// written is on; the variable the probes refine, the value itself where
/// it is a variable with no value and a new one that stands for it
/// otherwise; its type; and the constructors that fit, by number.
#[derive(Clone)]
struct Scrutinee {
    value: Value,
    variable: Local,
    type_: Value,
    numbers: Vec<u32>,
}

impl Scrutinee {
    /// A value as a case reads it: over the variable that stands for the
    /// scrutinee, so that the probe of a constructor computes it (as
    /// `cases.rs`, `generalized`, reads a hypothesis); as it is where the
    /// scrutinee is that variable, or where it does not occur. O(the
    /// value).
    fn read(&self, check: &mut Elaborator<'_>, value: Value) -> Value {
        if matches!(self.value, Value::Local(variable) if variable == self.variable) {
            return value;
        }
        match check.over_variable(value, self.value, self.variable) {
            Ok(Some(over)) => over,
            Ok(None) | Err(_) => value,
        }
    }
}

/// The request for a token at an address answered under each constructor
/// of the variable the address or a token's waits on, among the
/// candidates of the request (`Asking::candidate`).
pub(super) fn under_each_case(
    check: &mut Elaborator<'_>,
    node: Node,
    type_: Value,
    asked: &Asked,
    at: usize,
    asking: &Asking<'_>,
) -> Elab<Cased> {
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
        crate::heads::where_it_stands(check, |check| match scrutinee(check, address, &live, at) {
            Err(Stop::Refusal(luminus_kernel::Refusal::Stuck(on))) => Ok(Err(on)),
            found => found.map(Ok),
        })?;
    let scrutinee = match found {
        Ok(Some(scrutinee)) => scrutinee,
        Ok(None) => return Ok(Cased::Not),
        Err(on) => return Err(Stop::Refusal(luminus_kernel::Refusal::Stuck(on))),
    };
    let addresses: Vec<Value> = live
        .iter()
        .map(|held| argument_of(check, held.type_, at))
        .collect::<Elab<_>>()?;
    // The token each case chooses: one whose address is the address asked
    // as the case reads both (`in_case`), else as the search compares two
    // addresses, which reads the refinement of a variable.
    let mut chosen = Vec::with_capacity(scrutinee.numbers.len());
    let mut lacking = None;
    for &number in &scrutinee.numbers {
        let found = under(check, &scrutinee, number, |check| {
            let asked_values = in_case(check, &scrutinee, address)?;
            let mut doubt = None;
            let mut answering = Vec::new();
            let mut above = Vec::new();
            for (index, held) in live.iter().enumerate() {
                let mut one = false;
                for value in in_case(check, &scrutinee, addresses[index])? {
                    for &asked_value in &asked_values {
                        if check.converts_as_it_stands(value, asked_value)? {
                            one = true;
                        }
                    }
                }
                // As the search compares two addresses, which reads the
                // refinement of a variable: at the address asked, and at
                // each value the case reads it as.
                for &asked_value in std::iter::once(&address).chain(&asked_values) {
                    if one {
                        break;
                    }
                    let (mut same, mut below) = (Vec::new(), Vec::new());
                    compare(
                        check,
                        node,
                        asked,
                        (at, asked_value),
                        held.clone(),
                        true,
                        (&mut same, &mut below, &mut Vec::new(), &mut Vec::new()),
                        &mut doubt,
                    )?;
                    one = !same.is_empty();
                    if let Some((_, steps)) = below.pop() {
                        above.push((index, steps));
                        break;
                    }
                }
                if one {
                    answering.push(index);
                }
            }
            Ok((answering, above, doubt))
        })?;
        match found {
            (answering, _, _) if answering.len() == 1 => chosen.push(Answering::At(answering[0])),
            // Pieces at the address, which the search joins, as it joins
            // them where the request fixes its part.
            (answering, _, _) if answering.len() > 1 && asked.roles.part.is_some() => {
                chosen.push(Answering::Joined(answering));
            }
            (answering, _, _) if answering.len() > 1 => {
                return Err(several(
                    check,
                    node,
                    answering.iter().map(|&index| &live[index]),
                ));
            }
            // A token above the address, which the search cuts down to it.
            (_, mut above, _) if above.len() == 1 => {
                let (index, steps) = above.remove(0);
                chosen.push(Answering::Cut(index, steps));
            }
            (_, _, doubt) => {
                lacking.get_or_insert(doubt);
            }
        }
    }
    if chosen.is_empty() {
        return Ok(Cased::Not);
    }
    if let Some(doubt) = lacking {
        return match doubt {
            Some(why) => Err(in_doubt(check, node, why)),
            None => Ok(Cased::Missing),
        };
    }
    if chosen
        .iter()
        .any(|answering| !matches!(answering, Answering::At(_)))
    {
        let held = moved_in_front(check, node, &scrutinee, (type_, asked, at), &live, &chosen)?;
        return Ok(Cased::Token(held));
    }
    let chosen: Vec<usize> = chosen
        .iter()
        .filter_map(|answering| match answering {
            Answering::At(index) => Some(*index),
            Answering::Joined(_) | Answering::Cut(..) => None,
        })
        .collect();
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
                .filter_map(|position| match is_open(check, asked.arguments[position]) {
                    Ok(true) => Some(Ok(position)),
                    Ok(false) => None,
                    Err(stop) => Some(Err(stop)),
                })
                .collect::<Elab<Vec<_>>>()?;
            (type_, open)
        } else {
            (tokens[0].type_, (0..asked.arguments.len()).collect())
        };
        for position in positions {
            let values = tokens
                .iter()
                .map(|held| argument_of(check, held.type_, position))
                .collect::<Elab<Vec<_>>>()?;
            let Some(read) = read(check, whole)? else {
                return Err(luminus_kernel::Wrong::Malformed.into());
            };
            let of = read.types[position];
            let value = one_value(check, node, &scrutinee, &values, of)?;
            whole = check.replaced(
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
/// constructors, a variable first (`cases.rs`, `waited`): the address
/// asked, the address of each token and the other side of each equation
/// in scope with one of those as a side. None where there is none.
fn scrutinee(
    check: &mut Elaborator<'_>,
    address: Value,
    live: &[Held],
    at: usize,
) -> Elab<Option<Scrutinee>> {
    let mut read = sides(check, address)?;
    for held in live {
        let theirs = argument_of(check, held.type_, at)?;
        read.extend(sides(check, theirs)?);
    }
    for waits in crate::cases::waited(check, &read)? {
        let (value, variable, type_) = match waits {
            crate::cases::Waited::Variable(variable) => {
                let type_ = check.local_type(variable);
                (Value::Local(variable), variable, type_)
            }
            // A scrutinee that is no variable is first bound with no name
            // (`language/tokens.md`, An address that is a `match`): a new
            // variable stands for it in the cases.
            crate::cases::Waited::Value(value) => match check.matched_type(value)? {
                Some(type_) => (value, check.proof_binder(type_), type_),
                None => continue,
            },
        };
        let Some(count) = check.constructors_split(type_)? else {
            continue;
        };
        let scrutinee = Scrutinee {
            value,
            variable,
            type_,
            numbers: Vec::new(),
        };
        let mut numbers = Vec::with_capacity(count);
        for number in 0..count as u32 {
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
fn in_case(check: &mut Elaborator<'_>, scrutinee: &Scrutinee, value: Value) -> Elab<Vec<Value>> {
    let mut values = vec![scrutinee.read(check, value)];
    let mut at = 0;
    while at < values.len() {
        let value = values[at];
        at += 1;
        let computed = check.weak_head(value)?;
        let mut met = vec![scrutinee.read(check, computed)];
        for side in sides(check, value)?.into_iter().skip(1) {
            met.push(scrutinee.read(check, side));
        }
        for new in met {
            let mut seen = false;
            for &old in &values {
                if check.converts_as_it_stands(old, new)? {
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
fn sides(check: &mut Elaborator<'_>, value: Value) -> Elab<Vec<Value>> {
    let mut read = vec![value];
    for (_, type_) in crate::unify::equations_of_sides(check, (value, value))? {
        let Some([_, left, right]) = check.equal_sides(type_)? else {
            continue;
        };
        if check.converts_as_it_stands(left, value)? {
            read.push(right);
        } else if check.converts_as_it_stands(right, value)? {
            read.push(left);
        }
    }
    Ok(read)
}

/// What `ask` answers with the variable refined to the constructor of
/// that number, where it fits.
fn under_fitting<T>(
    check: &mut Elaborator<'_>,
    scrutinee: &Scrutinee,
    number: u32,
    ask: impl FnOnce(&mut Elaborator<'_>) -> Elab<T>,
) -> Elab<Option<T>> {
    let environment = check.writer().environment_now();
    let Some(probe) = check.probe(
        scrutinee.type_,
        Value::Local(scrutinee.variable),
        number,
        environment,
    )?
    else {
        return Ok(None);
    };
    let answer = check.nested(ask);
    check.unprobe(probe);
    answer.map(Some)
}

/// What `ask` answers under the constructor of that number, which fits.
fn under<T>(
    check: &mut Elaborator<'_>,
    scrutinee: &Scrutinee,
    number: u32,
    ask: impl FnOnce(&mut Elaborator<'_>) -> Elab<T>,
) -> Elab<T> {
    match under_fitting(check, scrutinee, number, ask)? {
        Some(answer) => Ok(answer),
        None => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// An argument of type `of` that is `values` in the cases, in order, as
/// one value: the value one case computes it to where it is that in
/// every case, and otherwise the `match` on the variable of each.
fn one_value(
    check: &mut Elaborator<'_>,
    node: Node,
    scrutinee: &Scrutinee,
    values: &[Value],
    of: Value,
) -> Elab<Value> {
    // Whether it is one value reads the values where the step stands,
    // through the door of a loop's head.
    let one = crate::heads::where_it_stands(check, |check| alike(check, scrutinee, values))?;
    if let Some(one) = one {
        return Ok(one);
    }
    cased_value(check, node, scrutinee, values, of)
}

/// The `match` on the scrutinee of `values` in the cases, in order, at
/// `of`: a value that stands in a type, so its value alone is read.
fn cased_value(
    check: &mut Elaborator<'_>,
    node: Node,
    scrutinee: &Scrutinee,
    values: &[Value],
    of: Value,
) -> Elab<Value> {
    check.aside(|check| {
        let typed = check.walked(|check| {
            let motive = check.written_typed(of)?;
            let motive = check.as_expected(&motive)?;
            matched(
                check,
                node,
                scrutinee,
                motive,
                &mut |check, case, expected| {
                    Ok(crate::unify::written_back(check, values[case], expected)?)
                },
            )
        })?;
        let value = check.value(&typed);
        check.given_up(typed);
        Ok(value?)
    })
}

/// The one value `values` are in every case, where they are one: the
/// first as it stands where all convert with it, else the value one case
/// computes it to where every case converts with that. Writes nothing.
fn alike(
    check: &mut Elaborator<'_>,
    scrutinee: &Scrutinee,
    values: &[Value],
) -> Elab<Option<Value>> {
    let mut alike = true;
    for &value in &values[1..] {
        if !check.converts_as_it_stands(value, values[0])? {
            alike = false;
            break;
        }
    }
    if alike {
        return Ok(Some(values[0]));
    }
    for (case, &number) in scrutinee.numbers.iter().enumerate() {
        let candidate = under(check, scrutinee, number, |check| {
            Ok(check.weak_head(values[case])?)
        })?;
        let mut every = true;
        for (other, &number) in scrutinee.numbers.iter().enumerate() {
            let value = values[other];
            if !under(check, scrutinee, number, |check| {
                check.converts_as_it_stands(candidate, value)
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
fn written_in_front(
    check: &mut Elaborator<'_>,
    node: Node,
    scrutinee: &Scrutinee,
    (live, fields): (&[Held], &[Vec<usize>]),
    types: &[Value],
) -> Elab<Held> {
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    let count = types.len();
    let made = crate::front::write_in_front(check, statement, (), |check, ()| {
        let began = check.began();
        let motive = if count == 1 {
            check.written_typed(types[0])?
        } else {
            crate::signatures::tuple_type_driven(
                check,
                count,
                |check, position, _| {
                    Ok(luminus_kernel::BinderPart {
                        name: None,
                        mark: None,
                        constant: false,
                        type_: check.written_typed(types[position])?,
                    })
                },
                |_, _, _, _| Ok(luminus_kernel::DefaultPart::Written),
                |check, _, local| check.elaboration.enter(None, local),
            )?
        };
        let motive = check.as_expected(&motive)?;
        let typed = check.walked_apart(|check| {
            check
                .given_to_name(motive.type_(), |check| {
                    matched(
                        check,
                        node,
                        scrutinee,
                        motive,
                        &mut |check, case, expected| {
                            let tokens = &fields[case];
                            if count == 1 {
                                let token = written(check, &live[tokens[0]])?;
                                return crate::expression::checked(check, node, token, expected);
                            }
                            crate::call::tupled(check, expected, count, |check, parameter| {
                                let token = written(check, &live[tokens[parameter.position]])?;
                                crate::expression::checked(check, node, token, parameter.expected)
                            })
                        },
                    )
                })
                .map_err(Stop::from)
                .and_then(|typed| typed)
        })?;
        crate::front::opened(check, node, &began, typed, count)
    })?;
    match made.as_deref() {
        Some([first, ..]) => held_local(check, *first),
        _ => Err(no_room(check, node)),
    }
}

/// The `match` on the variable at `motive`, with a branch for each
/// constructor that fits, whose body `branch` gives at the type of the
/// branch, the case by its place among those that fit. The fields and
/// the hypotheses of a branch are names of the scope while it is walked.
fn matched(
    check: &mut Elaborator<'_>,
    node: Node,
    scrutinee: &Scrutinee,
    motive: Expected,
    branch: &mut dyn FnMut(&mut Elaborator<'_>, usize, Expected) -> Elab<Typed>,
) -> Elab<Typed> {
    let subject = check.subject();
    let typed = match scrutinee.value {
        Value::Local(variable) => check.variable(Fresh::NEW, variable)?,
        value => {
            let of = check.written_typed(scrutinee.type_)?;
            let of = check.as_expected(&of)?;
            crate::unify::written_back(check, value, of)?
        }
    };
    let asking = check.eliminate(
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
    let abstracted = crate::rows::abstracts(check, scrutinee.value, scrutinee.type_)?;
    let motive =
        crate::rows::motive_read_off(check, motive, scrutinee.value, asking.inside(), abstracted)?;
    let mut step: SplitStep<OfMatch> = asking.answer(check, motive)?;
    loop {
        let next = match step {
            SplitStep::AsksHypothesis(asking) => {
                let stated = crate::rows::stated(check, node, &asking.hypothesis())?;
                asking.answer(check, stated)
            }
            SplitStep::AsksBranch(mut asking) => {
                let depth = check.elaboration.scope.len();
                let offer = asking.offer();
                let Arm::Constructor(number) = offer.arm else {
                    return Err(luminus_kernel::Wrong::Malformed.into());
                };
                let names = vec![None; offer.fields.len()];
                let expected = offer.expected;
                let bound: Vec<Value> = offer
                    .fields
                    .iter()
                    .chain(offer.hypotheses)
                    .copied()
                    .collect();
                for local in bound {
                    check.elaboration.enter(None, local);
                }
                let case = scrutinee
                    .numbers
                    .iter()
                    .position(|&fits| fits == number)
                    .ok_or(luminus_kernel::Wrong::Malformed)?;
                let body = check.nested(|check| branch(check, case, expected));
                check.elaboration.leave(depth);
                asking.answer(check, BranchPart { names, body: body? })
            }
            SplitStep::Waits(waiting) => crate::unify::answered(check, *waiting)?,
            SplitStep::Ends(ends) => {
                return match ends {
                    MatchEnds::Typed(typed) => Ok(typed),
                    // A variant of no quotient owes no proof.
                    MatchEnds::AsksBranchAt(_) | MatchEnds::AsksRespects(_) => {
                        Err(luminus_kernel::Wrong::Malformed.into())
                    }
                };
            }
        };
        step = next?;
    }
}

/// How a case answers a request, read under its probe as the search
/// answers one (`address.rs`, `by_address`): by one token at the address,
/// or by the moves its branch writes: the pieces at the address joined,
/// or the token above it cut down to it by those steps. Each token by its
/// place among the candidates.
enum Answering {
    At(usize),
    Joined(Vec<usize>),
    Cut(usize, Vec<crate::addresses::Step>),
}

impl Answering {
    /// The candidates the case takes.
    fn taken(&self) -> Vec<usize> {
        match self {
            Self::At(index) | Self::Cut(index, _) => vec![*index],
            Self::Joined(indices) => indices.clone(),
        }
    }
}

/// The cases of an address of which one answers by moves: the `match`
/// the checker writes gives, in each branch, the token that answers and
/// what the case holds of the tokens some case takes, each as it is
/// where its case took nothing of it, and what the moves left of it.
/// Each branch is a front (`front::body`), so the moves its search
/// writes stand under the case's refinement, as in a branch of the
/// program. Where a case moves a token, the cases hold different tokens:
/// the second field is of the `match` of the scrutinee over what each
/// holds, and the cases take it apart again after the read or the
/// statement that used the token (`rejoined`), as the branches of a
/// program's `match` meet at its end. Each argument of the token that
/// answers that the request leaves open, and what each case holds, is an
/// unknown its branch fixes. O(the constructors that fit), each a search
/// by address in its branch.
fn moved_in_front(
    check: &mut Elaborator<'_>,
    node: Node,
    scrutinee: &Scrutinee,
    (type_, asked, at): (Value, &Asked, usize),
    live: &[Held],
    chosen: &[Answering],
) -> Elab<Held> {
    let mut taken: Vec<usize> = chosen.iter().flat_map(Answering::taken).collect();
    taken.sort_unstable();
    taken.dedup();
    let taken: Vec<Held> = taken.into_iter().map(|index| live[index].clone()).collect();
    let cases = scrutinee.numbers.len();
    // An argument the request leaves open, or one that names a binder its
    // call gives last, which no move in front may read, is left to each
    // case.
    let mut answer = type_;
    for position in 0..asked.arguments.len() {
        let argument = asked.arguments[position];
        if !is_open(check, argument)? && !names_given_last(check, argument)? {
            continue;
        }
        let Some(read) = read(check, answer)? else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let of = read.types[position];
        let values = holes(check, node, of, cases)?;
        let value = cased_value(check, node, scrutinee, &values, of)?;
        answer = check.replaced(
            answer,
            &[Step::Unfold, Step::Argument(position as u32)],
            value,
        )?;
    }
    let first = crate::expression::unknown_type(check, at_node(node))?;
    let sort = first.type_();
    let mut holding = vec![check.value(&first)?];
    holding.extend(holes(check, node, sort, cases - 1)?);
    let rest = cased_value(check, node, scrutinee, &holding, sort)?;
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    let fields = [answer, rest];
    let mut where_answered = Vec::with_capacity(cases);
    let made = crate::front::write_in_front(check, statement, (), |check, ()| {
        let began = check.began();
        let motive = tuple_of_types(check, &fields)?;
        let motive = check.as_expected(&motive)?;
        let typed = check.walked_apart(|check| {
            check
                .given_to_name(motive.type_(), |check| {
                    matched(
                        check,
                        node,
                        scrutinee,
                        motive,
                        &mut |check, case, expected| {
                            crate::front::body(check, (expected, None), |check| {
                                let (typed, answered) = moved_branch(
                                    check,
                                    node,
                                    (&chosen[case], live, at),
                                    &taken,
                                    expected,
                                )?;
                                where_answered.push(answered);
                                Ok(typed)
                            })
                        },
                    )
                })
                .map_err(Stop::from)
                .and_then(|typed| typed)
        })?;
        crate::front::opened(check, node, &began, typed, 2)
    })?;
    let Some([answered, held_rest]) = made.as_deref() else {
        return Err(no_room(check, node));
    };
    check.elaboration.logs.cased.push(Rejoin {
        node,
        scrutinee: (
            scrutinee.value,
            scrutinee.variable,
            scrutinee.type_,
            scrutinee.numbers.clone(),
        ),
        rest: *held_rest,
        taken: taken.iter().map(|held| held.type_).collect(),
        answered: (type_, at, where_answered),
    });
    held_local(check, *answered)
}

/// The branch of a case whose answer may move tokens: the token that
/// answers, by the moves the case was read to need, written in front of
/// the branch, and cast where its address is the one asked by what the
/// branch proves; and the tuple of what the case holds of the tokens some
/// case takes: each still whole, then each the moves of the branch made,
/// in the order of the scope. The address the token that answers is at.
/// O(the tokens of the scope) beside the moves.
fn moved_branch(
    check: &mut Elaborator<'_>,
    node: Node,
    (answering, live, at): (&Answering, &[Held], usize),
    some_case_takes: &[Held],
    expected: Expected,
) -> Elab<(Typed, Value)> {
    let start = check.elaboration.scope.len();
    let mut answered: Option<Held> = None;
    let typed = crate::call::tupled(check, expected, 2, |check, parameter| {
        if parameter.position == 0 {
            let pieces = match answering {
                Answering::At(index) => vec![live[*index].clone()],
                Answering::Cut(index, steps) => {
                    vec![cut_down(check, node, live[*index].clone(), steps)?]
                }
                Answering::Joined(indices) => {
                    indices.iter().map(|&index| live[index].clone()).collect()
                }
            };
            // What the search does once the pieces at the address are
            // found (`by_address`): the part taken of them, then the
            // content.
            let (asked, at) = asked_at(check, parameter.expected)?;
            let address = asked.arguments[at];
            let held = match taken(check, node, &asked, Some(address), pieces, true)? {
                Taken::Held(held) => held,
                Taken::Waits { .. } => return Err(no_room(check, node)),
            };
            let held = match asked.roles.content {
                Some(content) => content_taken(check, node, &asked, held, content, (true, false))?,
                None => held,
            };
            let token = written(check, &held)?;
            answered = Some(held);
            return crate::expression::checked(check, node, token, parameter.expected);
        }
        let mut held = Vec::new();
        let live = crate::unify::live_held(check)?;
        for token in some_case_takes {
            if live.iter().any(|(_, other)| same_token(other, token)) {
                held.push(token.clone());
            }
        }
        for (position, token) in live {
            let made_here = position >= start;
            let the_answer = answered
                .as_ref()
                .is_some_and(|answer| same_token(answer, &token));
            if made_here && !the_answer {
                held.push(token);
            }
        }
        let types: Vec<Value> = held.iter().map(|token| token.type_).collect();
        let tuple_type = tuple_of_types(check, &types)?;
        let tuple_type = check.as_expected(&tuple_type)?;
        let tuple = crate::call::tupled(check, tuple_type, held.len(), |check, field| {
            let token = written(check, &held[field.position])?;
            crate::expression::checked(check, node, token, field.expected)
        })?;
        crate::expression::checked(check, node, tuple, parameter.expected)
    })?;
    let answered = answered.ok_or(luminus_kernel::Wrong::Malformed)?;
    let address = argument_of(check, answered.type_, at)?;
    Ok((typed, address))
}

/// A request of a type with an address, each argument at its weak head:
/// one that is the `match` of the scrutinee computes, in a branch, to
/// what its case gives, an unknown the token found fixes. The request and
/// the place of its address.
fn asked_at(check: &mut Elaborator<'_>, expected: Expected) -> Elab<(Asked, usize)> {
    let Some(mut asked) = read(check, expected.type_())? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    for argument in &mut asked.arguments {
        *argument = check.weak_head(*argument)?;
    }
    let Some(at) = asked.roles.address else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok((asked, at))
}

/// The token of a type with an address that the search finds where the
/// walk stands, with its moves written in front: what an unknown of the
/// type stands for is fixed by the token found.
fn answered_at(
    check: &mut Elaborator<'_>,
    node: Node,
    expected: Expected,
    (given, taken): (Option<Local>, &[Held]),
) -> Elab<Held> {
    let type_ = expected.type_();
    let (asked, at) = asked_at(check, expected)?;
    let asking = Asking {
        moves: true,
        given,
        taken,
        meeting: false,
    };
    match by_address(check, node, (type_, &asked), at, asking)? {
        Found::Token(held) => Ok(held),
        Found::Missing(went) => Err(missing(check, node, None, went)),
        _ => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// `count` unknowns of type `of`, made where the walk stands, each a value
/// a branch fixes.
fn holes(check: &mut Elaborator<'_>, node: Node, of: Value, count: usize) -> Elab<Vec<Value>> {
    let mut values = Vec::with_capacity(count);
    for _ in 0..count {
        let typed = check.written_typed(of)?;
        let expected = check.as_expected(&typed)?;
        let (_, hole) =
            crate::expression::unknown_at(check, expected, at_node(node), Purpose::Made)?;
        values.push(check.value(&hole)?);
    }
    Ok(values)
}

/// The tuple type of these types, each a binder with no name.
fn tuple_of_types(check: &mut Elaborator<'_>, types: &[Value]) -> Elab<Typed> {
    crate::signatures::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            Ok(luminus_kernel::BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(types[position])?,
            })
        },
        |_, _, _, _| Ok(luminus_kernel::DefaultPart::Written),
        |check, _, local| check.elaboration.enter(None, local),
    )
}

/// The token the use of what the cases found gave back, at the address
/// asked, found where the walk stands: its content and its part are what
/// the use left. O(one search).
fn given_back(
    check: &mut Elaborator<'_>,
    node: Node,
    (asked_type, rest): (Value, Local),
) -> Elab<Held> {
    let Some(asked) = read(check, asked_type)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let mut left = asked_type;
    for position in [asked.roles.content, asked.roles.part]
        .into_iter()
        .flatten()
    {
        let of = asked.types[position];
        let hole = holes(check, node, of, 1)?[0];
        left = check.replaced(left, &[Step::Unfold, Step::Argument(position as u32)], hole)?;
    }
    let asked_left = check.written_typed(left)?;
    let asked_left = check.as_expected(&asked_left)?;
    let held = answered_at(check, node, asked_left, (Some(rest), &[]))?;
    // What the use left fixes the unknowns asked for it.
    match crate::unify::converted(check, left, held.type_)? {
        luminus_kernel::Conversion::Equal => Ok(held),
        _ => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// A local bound in front of the statement in work, at a type: the binder
/// of a function is read there by the root of the address of each token
/// it holds. Cast along what the branch proves where its type is not the
/// local's, as a token at the address its case answered at.
fn bound_at(check: &mut Elaborator<'_>, node: Node, local: Local, type_: Value) -> Elab<()> {
    let began = check.began();
    let type_ = check.written_typed(type_)?;
    let type_ = check.as_expected(&type_)?;
    let part = check.variable(Fresh::NEW, local)?;
    let part = crate::expression::checked(check, node, part, type_)?;
    match crate::front::bound_local(check, node, &began, part)? {
        Some(_) => Ok(()),
        None => Err(no_room(check, node)),
    }
}

/// What the cases of an address held, to be taken apart again
/// (`moved_in_front`): where the `match` was asked, its scrutinee (the
/// value, the variable that stood for it, its type and the constructors
/// that fit), the local of what the cases held, the type of each token
/// some case took, and where the token that answered was.
pub(crate) struct Rejoin {
    node: Node,
    scrutinee: (Value, Local, Value, Vec<u32>),
    rest: Local,
    taken: Vec<Value>,
    /// The type the request asked, the place of its address, and the
    /// address the token that answered is at in each case.
    answered: (Value, usize, Vec<Value>),
}

/// Where a read began, for what it leaves to be done after it: the
/// accesses a fact thawed and the cases taken apart since.
#[derive(Clone, Copy)]
pub(crate) struct ReadBegan {
    pub(crate) thawed: usize,
    pub(crate) cased: usize,
}

impl ReadBegan {
    pub(crate) fn now(check: &Elaborator<'_>) -> Self {
        Self {
            thawed: check.elaboration.logs.thawed.len(),
            cased: check.elaboration.logs.cased.len(),
        }
    }
}

/// Takes apart again, after the statement that used them, what the cases
/// of an address held since `since`: each a statement of its own
/// (`rejoin`).
pub(crate) fn rejoined<'s>(check: &mut Elaborator<'s>, since: usize) -> Elab<()> {
    let cased = check.elaboration.logs.cased.split_off(since);
    for rejoining in cased {
        let node = rejoining.node;
        let mut walk = |check: &mut Elaborator<'s>| rejoin(check, &rejoining);
        let since = crate::unify::Since::begin(check);
        crate::statements::bind_walked(check, node, &mut walk)?;
        crate::unify::settle_statement(check, since)?;
    }
    Ok(())
}

/// Takes apart again, in front of the statement in work, what the cases
/// of an address held since `since`, once a read gave back what they
/// found.
pub(crate) fn rejoined_in_front(check: &mut Elaborator<'_>, since: usize) -> Elab<()> {
    let cased = check.elaboration.logs.cased.split_off(since);
    for rejoining in cased {
        let began = check.began();
        let typed = rejoin(check, &rejoining)?;
        if crate::front::bound_local(check, rejoining.node, &began, typed)?.is_none() {
            return Err(luminus_kernel::Wrong::Malformed.into());
        }
    }
    Ok(())
}

/// The tokens the cases of an address took, found again in each case:
/// the `match` on the scrutinee whose branch, a front, binds what its case
/// held and asks the search for each token taken at its address, its
/// content left to the case. Each is of the type it had, its content the
/// `match` of the scrutinee over what each case holds, as the tokens the
/// branches of a program's `match` leave meet (`meetings.rs`). O(the
/// constructors that fit), each a search for each token taken.
fn rejoin(check: &mut Elaborator<'_>, rejoining: &Rejoin) -> Elab<Typed> {
    let node = rejoining.node;
    let (value, variable, type_, numbers) = rejoining.scrutinee.clone();
    let scrutinee = Scrutinee {
        value,
        variable,
        type_,
        numbers,
    };
    let cases = scrutinee.numbers.len();
    let mut types = Vec::with_capacity(rejoining.taken.len());
    for &taken in &rejoining.taken {
        let mut whole = taken;
        if let Some(read) = read(check, taken)?
            && let Some(content) = read.roles.content
        {
            let of = read.types[content];
            let values = holes(check, node, of, cases)?;
            let value = cased_value(check, node, &scrutinee, &values, of)?;
            whole = check.replaced(
                whole,
                &[Step::Unfold, Step::Argument(content as u32)],
                value,
            )?;
        }
        types.push(whole);
    }
    // The motive is a function of what the cases held (the convoy of
    // Chlipala's "Certified Programming with Dependent Types", 8.4): its
    // type mentions the scrutinee, so each branch binds it at the type its
    // case gives it, which no refinement need compute where the scrutinee
    // is no variable.
    let rest = rejoining.rest;
    let (asked_type, at, answered) = &rejoining.answered;
    let back = given_back(check, node, (*asked_type, rest))?;
    let binders = [check.local_type(rest), back.type_];
    let (motive, _) = crate::signatures::function_type_driven(
        check,
        2,
        Some(luminus_terms::Kind::Runs),
        (None, None),
        |check, position, _| {
            Ok(luminus_kernel::BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(binders[position])?,
            })
        },
        |_, _, _, _| Ok(luminus_kernel::DefaultPart::Written),
        |check, _, local| check.elaboration.enter(None, local),
        |check, _| tuple_of_types(check, &types),
    )?;
    let motive = check.as_expected(&motive)?;
    let function = check.walked(|check| {
        matched(
            check,
            node,
            &scrutinee,
            motive,
            &mut |check, case, expected| {
                crate::functions::function_driven(
                    check,
                    (expected, None),
                    Some(luminus_terms::Kind::Runs),
                    2,
                    |_, _| None,
                    |check, _, local, _| check.elaboration.enter(None, local),
                    |check, _, result| {
                        crate::front::body(check, (result, None), |check| {
                            // What the case held and the token given back,
                            // each bound in front, the token at the address
                            // its case answered at.
                            let locals: Vec<Local> = check.elaboration.scope
                                [check.elaboration.scope.len() - 2..]
                                .iter()
                                .filter_map(|entry| match entry.local {
                                    Value::Local(local) => Some(local),
                                    _ => None,
                                })
                                .collect();
                            let [held, given] = locals[..] else {
                                return Err(luminus_kernel::Wrong::Malformed.into());
                            };
                            let held_type = check.local_type(held);
                            bound_at(check, node, held, held_type)?;
                            let given_type = check.local_type(given);
                            let given_type = check.replaced(
                                given_type,
                                &[Step::Unfold, Step::Argument(*at as u32)],
                                answered[case],
                            )?;
                            bound_at(check, node, given, given_type)?;
                            crate::call::tupled(check, result, types.len(), |check, field| {
                                let held = answered_at(
                                    check,
                                    node,
                                    field.expected,
                                    (Some(rest), std::slice::from_ref(&back)),
                                )?;
                                let token = written(check, &held)?;
                                crate::expression::checked(check, node, token, field.expected)
                            })
                        })
                    },
                )
            },
        )
    })?;
    let rest_held = held_local(check, rest)?;
    let held = crate::expression::Operand::Walked {
        node,
        part: token_walked(check, &rest_held)?,
    };
    let given = crate::expression::Operand::Walked {
        node,
        part: token_walked(check, &back)?,
    };
    crate::expression::call_written(check, node, function, vec![(None, held), (None, given)])
}
