//! A call the checker writes over operands (`call_written`), the one
//! driver of the rule of a call whose entries are filled
//! (`fill_and_call`), and what a call passes for a binder it leaves out
//! (`left_out`): the fuel of a part in work (`at_call`), the token the
//! call gives last (`answered_last`), or an unknown that carries what
//! the end of its statement needs to fill it; and the value of a type
//! with every entry left out (`built`), the tuple or the one constructor
//! of a `type` (`constructing`). The search for tokens writes its moves
//! through it, and the walk its forms: an operand that is a part of the
//! source is walked by the walk, which hands its own walk of an entry to
//! the call it writes (`WalkEntry`), and a call the search writes has none
//! (`no_entry`). So nothing here calls the walk.
//!
//! Time: a call costs its steps, each answered once, beside the walk of
//! each operand; the fuel at a call the frames of the fuels in work.
//!
//! tidy(mentions_role): `Empty` as the type of the hole a body the contradiction refutes matches on
//! (`refuted_body`), taken by `as_expected`

use crate::call::CallInWork;
use crate::call::checked::Answer;
use crate::call::checked::checked;
use crate::call::checked::stand_at;
use crate::in_front::alone;
use crate::moves::written;
use crate::search::contradiction::refuted_arguments;
use crate::view::Tokens;
use crate::waits::waiting::claimed_by_type;
use crate::waits::waiting::moved_token;
use luminus_abstract_syntax::Name;
use luminus_abstract_syntax::Node;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_report::blame::text;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Reading as _;
use luminus_checker_state::checker::Stop;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::checker::address;
use luminus_checker_state::checker::node as at_node;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::path_index;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_unification::operands::Operand;
use luminus_checker_unification::unify::is_fact;
use luminus_checker_unification::unify::unknown_at;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::Code;
use luminus_diagnostics::Message;
use luminus_diagnostics::Value as Named;
use luminus_names::names::Constructor;
use luminus_names::role_table::Role;
use luminus_rules::Asked;
use luminus_rules::DefaultShape;
use luminus_rules::Expected;
use luminus_rules::Fresh;
use luminus_rules::Held;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::Shape;
use luminus_rules::Subject;
use luminus_rules::Typed;
use luminus_rules::Value;
use luminus_rules::terms::Target;
use luminus_rules::{Parameter, Sign};

/// How whoever writes a call walks an operand that is a part of the
/// source against its binder: given the call, the entry, the binder and
/// its sign (`luminus_checker`, `entries.rs`, `argument`). A call the search for tokens
/// writes has no such operand (`no_entry`).
type WalkEntry<'e, L> = &'e mut dyn FnMut(&mut L, Node, Node, Parameter, &Sign) -> Stopping<Answer>;

/// The walk of an entry of a call that has none: a call the search for
/// tokens writes gives values and parts it walked, never a part of the
/// source, so one is malformed.
pub(crate) fn no_entry<L>(_: &mut L, _: Node, _: Node, _: Parameter, _: &Sign) -> Stopping<Answer> {
    Err(luminus_rules::Wrong::malformed().into())
}

/// The rule of a call of a function of the library, over operands the
/// checker gives: each fills the binder of its name where it has one
/// and the function a binder so named (`binder_names`), and the next
/// binder that writes no default otherwise. A binder none fills is left out, as in a call
/// of the source. An operand that is a part of the source is walked by
/// `entry`.
pub fn call_written<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    function: Typed,
    operands: Vec<(Option<&str>, Operand)>,
    entry: WalkEntry<'_, L>,
) -> Stopping<Typed> {
    let telescope = check
        .tokens()
        .checker
        .rules
        .converting()
        .telescope(function.type_())?;
    let signs = check.checker().rules.converting().signature(&telescope)?;
    let filled = filled_by_name(check, &function, &signs, operands)?;
    stand_at(check.tokens().checker, at_node(node));
    let subject = check.checker().rules.counting().subject();
    fill_and_call(check, node, function, subject, signs, filled, entry)
}

/// Each binder of a function of signature `signs` filled by the operand
/// of its name, and each written binder left by the next operand with no
/// name. O(the binders and the operands).
fn filled_by_name<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    function: &Typed,
    signs: &[luminus_rules::Sign],
    operands: Vec<(Option<&str>, Operand)>,
) -> Stopping<Vec<Option<Operand>>> {
    let names = binder_names(check, function, signs)?;
    let mut filled: Vec<Option<Operand>> = (0..signs.len()).map(|_| None).collect();
    let mut by_position = Vec::new();
    for (name, operand) in operands {
        let named = name.and_then(|name| names.iter().position(|named| *named == Some(name)));
        match named.filter(|position| filled[*position].is_none()) {
            Some(position) => filled[position] = Some(operand),
            None => by_position.push(operand),
        }
    }
    let mut by_position = by_position.into_iter();
    for (slot, sign) in filled.iter_mut().zip(signs) {
        if slot.is_none() && sign.asked == Asked::Written {
            *slot = by_position.next();
        }
    }
    if by_position.next().is_some() {
        return Err(Stop::from(luminus_rules::Wrong::ArgumentCount));
    }
    Ok(filled)
}

/// `call_written`, of a function written after the subject of the call
/// was announced: a use of a local in it is then read as the callee's,
/// as the walk reads one it announced the call of before it walked the
/// callee. A tracked function held `ghost` is called so, and a value
/// held so read as a value is erased where a value must exist.
pub(crate) fn call_written_under<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    (subject, function): (luminus_rules::Subject, Typed),
    operands: Vec<(Option<&str>, Operand)>,
    entry: WalkEntry<'_, L>,
) -> Stopping<Typed> {
    let telescope = check
        .tokens()
        .checker
        .rules
        .converting()
        .telescope(function.type_())?;
    let signs = check.checker().rules.converting().signature(&telescope)?;
    let filled = filled_by_name(check, &function, &signs, operands)?;
    stand_at(check.tokens().checker, at_node(node));
    fill_and_call(check, node, function, subject, signs, filled, entry)
}

/// The name each binder of a function, of signature `signs`, is given
/// under at a call the checker writes: a role's as its expected text
/// names it, which the declaration fits by place (`luminus_checker`,
/// `expected_types.rs`, `fits_expected`); any other function's as it
/// declares it. O(the binders).
pub fn binder_names<'n, 's, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    function: &Typed,
    signs: &'n [Sign],
) -> Stopping<Vec<Option<&'n str>>> {
    let callee = check.tokens().typing().value(function)?;
    let texts = match check.tokens().typing().member_alone(callee)? {
        Some(mentioned) => check
            .checker()
            .members
            .played_by(mentioned.block, mentioned.member)
            .and_then(luminus_checker_state::roles::binder_names)
            .filter(|names| names.len() == signs.len()),
        None => None,
    };
    Ok(match texts {
        Some(texts) => texts,
        None => signs.iter().map(|sign| sign.name.as_deref()).collect(),
    })
}

/// The rule of a tuple whose entries are filled, against the tuple type
/// expected, whose binders `telescope` opened where it is one: each binder
/// its entry, walked by `entry`, or what a tuple that leaves it out gets,
/// and each binder given last what the search gives it. A tuple of the
/// source and the value of a tuple type with every entry left out
/// (`built`) are this one driver. O(the entries) beside what each costs.
pub fn fill_and_tuple<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    expected: Expected,
    (telescope, signs): (Option<luminus_rules::Telescope>, &[Sign]),
    fields: &[Option<Node>],
    entry: WalkEntry<'_, L>,
) -> Stopping<Typed> {
    let last = match telescope {
        Some(telescope) => {
            let left_out = entries_left_out(&check.tokens(), fields);
            let waiting = entries_waiting(&check.tokens(), fields);
            crate::call::given_last(&mut check.asking(), &telescope, &left_out, &waiting)?
        }
        None => Vec::new(),
    };
    let step = check
        .tokens()
        .typing()
        .tuple(Fresh::NEW, expected, signs.len())?;
    crate::call::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        match fields[position] {
            Some(given) => entry(check, node, given, parameter, &signs[position]),
            None => left_out(&mut check.tokens(), node, parameter, &signs[position]),
        }
    })
}

/// The rule of a call whose entries are filled: each binder its operand,
/// or what a call that leaves it out gets. An operand that is a part of
/// the source is walked by `entry`.
pub fn fill_and_call<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    function: Typed,
    subject: Subject,
    signs: Vec<luminus_rules::Sign>,
    mut filled: Vec<Option<Operand>>,
    entry: WalkEntry<'_, L>,
) -> Stopping<Typed> {
    let count = signs.len();
    let function =
        crate::call::checked::inferred_here(&mut check.tokens().checker.rules, function)?;
    let callee = check.tokens().typing().value(&function)?;
    let telescope = check
        .tokens()
        .checker
        .rules
        .converting()
        .telescope(function.type_())?;
    let left_out: Vec<bool> = filled
        .iter()
        .map(|operand| match operand {
            None | Some(Operand::LeftOut(_)) => true,
            Some(Operand::Node(entry)) => entry_left_out(check.checker(), Some(*entry)),
            Some(Operand::Walked { .. } | Operand::Value { .. } | Operand::Values { .. }) => false,
        })
        .collect();
    let waiting: Vec<bool> = filled
        .iter()
        .map(|operand| match operand {
            Some(Operand::Node(entry)) => waits_for_its_type(check.checker(), Some(*entry)),
            None
            | Some(
                Operand::LeftOut(_)
                | Operand::Walked { .. }
                | Operand::Value { .. }
                | Operand::Values { .. },
            ) => false,
        })
        .collect();
    let last = crate::call::given_last(&mut check.asking(), &telescope, &left_out, &waiting)?;
    let step = check
        .checker()
        .typing()
        .call(Fresh::NEW, function, &subject, count)?;
    crate::call::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        // The fuel of a loop that reads a binder given last is given last
        // too.
        if filled[position].is_none()
            && (parameter.last || !crate::call::goes_last(&check.tokens(), position))
            && let Some(fuel) =
                crate::call::fuel::at_call(&mut check.tokens(), callee, &parameter, at_node(node))
        {
            return fuel.map(Answer::from);
        }
        // An entry given last is walked where it is asked again, so it
        // stays until then.
        let operand = if crate::call::goes_last(&check.tokens(), position)
            && !parameter.last
            && let Some(Operand::Node(given)) = filled[position]
        {
            Some(Operand::Node(given))
        } else {
            filled[position].take()
        };
        operand_answer(check, node, operand, parameter, &signs[position], entry)
    })
}

/// What a binder of a call or a field of a tuple the checker writes is
/// given: its operand, walked by `entry` where it is a part of the
/// source, or what stands for it where it is left out.
pub fn operand_answer<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    operand: Option<Operand>,
    parameter: luminus_rules::Parameter,
    sign: &luminus_rules::Sign,
    entry: WalkEntry<'_, L>,
) -> Stopping<Answer> {
    match operand {
        Some(Operand::Node(given)) => entry(check, node, given, parameter, sign),
        Some(Operand::Walked { node: at, part }) => {
            stand_at(check.tokens().checker, at_node(at));
            checked(&mut check.tokens(), at, part, parameter.expected).map(Answer::from)
        }
        Some(Operand::Value { node: at, value }) => {
            stand_at(check.tokens().checker, at_node(at));
            let type_ = parameter.expected.type_();
            let part = luminus_rules::Typing::part_apart(check, |check| {
                Ok::<_, Stop>(
                    check
                        .tokens()
                        .checker
                        .rules
                        .writing()
                        .written_operand(value, Some(type_))?,
                )
            })?;
            checked(&mut check.tokens(), at, part, parameter.expected).map(Answer::from)
        }
        Some(Operand::Values { node: at, values }) => {
            stand_at(check.tokens().checker, at_node(at));
            let count = values.len();
            crate::call::checked::tupled(check, parameter.expected, count, |check, field| {
                let part = values[field.position];
                let part = luminus_checker_unification::unify::written_back(
                    &mut check.asking(),
                    part,
                    field.expected,
                )?;
                checked(&mut check.tokens(), at, part, field.expected).map(Answer::from)
            })
            .map(Answer::from)
        }
        None | Some(Operand::LeftOut(_)) => left_out(&mut check.tokens(), node, parameter, sign),
    }
}

/// Whether an entry leaves its binder out: none is written, or `_`,
/// which asks the checker for the binder at this call as `= _` would
/// (`language/syntax.md`, `_` at a call). The one answer, for a call over
/// entries and over operands alike (`fill_and_call`): a token given `_`
/// is then searched for where a token left out is.
// tidy(decides is_hole): the one answer: an entry that leaves its binder out
pub fn entry_left_out(check: &Checker<'_>, entry: Option<Node>) -> bool {
    let statement = check.here.statement();
    entry.is_none_or(|entry| statement.expression(entry).is_hole())
}

/// Which binders the entries of a call leave out (`entry_left_out`).
pub fn entries_left_out(check: &Tokens<'_, '_>, filled: &[Option<Node>]) -> Vec<bool> {
    filled
        .iter()
        .map(|&entry| entry_left_out(check.checker, entry))
        .collect()
}

/// Whether an entry waits for its type and runs nothing: a form that
/// cannot begin without the type expected of it, nothing in which runs
/// where it stands. The rule of a call reads it last where its type is a
/// binder left out (`luminus_rules`, `Check::given_last`); one that runs
/// is read in its turn, so what runs keeps the order written
/// (`language/syntax.md`, Application). O(1): the reduced form
/// answers both of each node (`luminus_abstract_syntax`, `Statement::runs_nothing`).
fn waits_for_its_type(check: &Checker<'_>, entry: Option<Node>) -> bool {
    let statement = check.here.statement();
    entry.is_some_and(|entry| {
        statement.type_source(entry).needs_the_type_expected() && statement.runs_nothing(entry)
    })
}

/// Which entries of a call wait for their type (`waits_for_its_type`).
pub fn entries_waiting(check: &Tokens<'_, '_>, filled: &[Option<Node>]) -> Vec<bool> {
    filled
        .iter()
        .map(|&entry| waits_for_its_type(check.checker, entry))
        .collect()
}

/// What stands for a binder a call leaves out: an unknown of its type,
/// which carries what the end of the statement needs to fill it. A written
/// binder that runs is refused.
// tidy(waits stop_waits): a binder whose class waits is asked of the search, or left out as a
// binder the search answers once its type is a token's (`language/tokens.md`, Where the search
// runs)
pub fn left_out(
    check: &mut Tokens<'_, '_>,
    call: Node,
    parameter: Parameter,
    sign: &Sign,
) -> Stopping<Answer> {
    // What the binder is declared, which says what searches for it: a
    // token is found by the search alone, wherever the call stands
    // (`language/syntax.md`, Application, What is left out). Whether a
    // value found for it may stand where its argument does is the rules'
    // (`Typing::found_value`).
    let held = if parameter.erased {
        Ok(Held::Ghost)
    } else {
        check.checker.rules.converting().held(
            parameter.mark,
            parameter.expected.type_(),
            Held::Linear,
        )
    };
    let name = sign.name.clone();
    let default = match parameter.default {
        DefaultShape::Given(default) => Some(default),
        DefaultShape::Written | DefaultShape::Found => None,
    };
    // What the call gives last: a token of one value, searched for once
    // the other arguments are walked, at the first given last, and the
    // binders its type reads, made then, so that they stand after its
    // moves.
    if crate::call::goes_last(check, parameter.position) {
        if !parameter.last {
            let type_ = parameter.expected.type_();
            // A class not known yet is asked of the search, which waits
            // for it (`language/tokens.md`, Where the search runs).
            let searched = match held.decided() {
                Ok(Ok(Held::Tracked)) | Err(Stop::Waits(_)) => true,
                Ok(_) => false,
                Err(stop) => return Err(stop),
            };
            if searched || luminus_checker_unification::unify::is_fact(&mut check.asking(), type_)?
            {
                crate::call::asked_last(check.tokens, parameter.position, type_, parameter.mark);
            }
            crate::call::asked_empty(check, type_)?;
            return Ok(Answer::Last(call));
        }
        if let Some(found) =
            crate::call::called::answered_last(check, call, parameter, name.clone())?
        {
            return Ok(Answer::Given(found));
        }
    }
    // A binder declared `tracked` is a token whatever its type still waits
    // on (`language/syntax.md`, What is left out): the stage of the search
    // answers it once the head of its type is known (`stages.rs`, `staged`).
    let declared = parameter.mark == Some(luminus_rules::terms::Class::Tracked);
    let role = match held.decided() {
        Ok(Ok(Held::Tracked)) => Purpose::Token {
            name,
            later: luminus_checker_state::path_index::later(check.checker),
            default,
            mark: parameter.mark,
            moves: None,
        },
        Err(Stop::Waits(_)) if declared => Purpose::Token {
            name,
            later: luminus_checker_state::path_index::later(check.checker),
            default,
            mark: parameter.mark,
            moves: None,
        },
        // A binder that runs is never found: the rules refuse what is
        // found for it (`Typing::found_value`). A default on a binder that
        // runs is refused where it is declared.
        // One whose class is not known yet is a binder left out, which the
        // search answers once its type is a token's (`stages.rs`,
        // `ValueOpen`).
        Ok(Ok(_)) | Err(Stop::Waits(_)) => Purpose::Binder { name, default },
        Ok(Err(refused)) => return Err(refused.wrong().into()),
        Err(stop) => return Err(stop),
    };
    let found = (role, luminus_rules::FoundFor::LeftOut);
    let (unknown, typed) = luminus_checker_unification::unify::found_at(
        check.checker(),
        parameter.expected,
        at_node(call),
        found,
    )?;
    let made = check.typing().value(&typed)?;
    crate::call::made_for_left_out(check.tokens, made);
    // A proposition whose type holds no unknown a reading reads
    // (`Check::unknown_read`) is answered where it stands, by a hypothesis
    // in scope or a decider; only one whose type holds such an unknown
    // waits for the end of its statement, after the tokens
    // (`language/syntax.md`, A proposition left out): there the one taken
    // fixes the unknown, and one of a type of one value no answer fixes. So a token
    // the call gives last, whose type reads its proof, is searched for
    // with that proof in scope.
    let type_ = parameter.expected.type_();
    if check.checker.rules.converting().is_proposition(type_)?
        && check
            .checker
            .rules
            .converting()
            .unknown_read(type_, &[])?
            .is_none()
    {
        crate::waits::stages::answered_where_it_stands(check, unknown)?;
    }
    Ok(Answer::Given(typed))
}

/// Whether a binder is a token of one value, which a call that leaves it
/// out gives last, for the search to find once the call's other
/// arguments are walked.
// tidy(waits stop_waits): a binder whose class waits is no token given last: it is asked of the
// search where its statement ends
pub fn one_token(check: &mut luminus_rules::Check<'_>, parameter: &Parameter) -> Stopping<bool> {
    if parameter.erased {
        return Ok(false);
    }
    let type_ = parameter.expected.type_();
    // One whose class is not known yet is no token given last: it is
    // asked of the search where its statement ends, once it is known.
    match check.converting().class_of(type_).decided() {
        Ok(Ok(class)) => Ok(class.in_program == luminus_rules::Answer::No
            && class.used_once == luminus_rules::Answer::Yes
            && check.converting().one_value_type(type_)?),
        Err(Stop::Waits(_)) => Ok(false),
        Ok(Err(refused)) => Err(refused.wrong().into()),
        Err(stop) => Err(stop),
    }
}

/// A request the contradiction in scope answers, at `asked`: a hole the
/// contradiction decides where the request stands, so a step after it
/// reads a token and no unknown; where what its type leaves open is not
/// fixed yet, at the end of the statement or of the definition. Each
/// argument the request leaves open is decided by it too
/// (`language/tokens.md`, Where the hypotheses contradict).
pub(crate) fn contradiction_answers(
    check: &mut luminus_checker_goals::view::Searching<'_, '_>,
    node: Node,
    asked: Expected,
) -> Stopping<Typed> {
    let type_ = asked.type_();
    refuted_arguments(&mut check.searching(), node, type_)?;
    let (hole, typed) = luminus_checker_unification::unify::unknown_at(
        check.checker(),
        asked,
        at_node(node),
        Purpose::Hole,
    )?;
    if check
        .checker
        .rules
        .converting()
        .unknown_read(type_, &[])?
        .is_none()
    {
        luminus_checker_search::driver::contradicted(
            &mut check.searching(),
            hole,
            type_,
            at_node(node),
        )?;
    }
    Ok(typed)
}

/// The token for a binder of the call in work given last, asked again:
/// the token the search found, or an unknown where it waits. None where
/// the binder is no token the call asked, which its driver then answers.
fn answered_last(
    check: &mut Tokens<'_, '_>,
    node: Node,
    parameter: Parameter,
    name: Option<String>,
) -> Stopping<Option<Typed>> {
    // A value the search found for it, as the entries of a log.
    let variable = check
        .asking
        .innermost_given_last()
        .iter()
        .find(|(position, _)| *position == parameter.position)
        .map(|&(_, variable)| variable);
    let entry = variable.and_then(|variable| {
        let call = check.tokens.frames.last::<CallInWork>()?;
        let (_, value) = call
            .entries
            .iter()
            .find(|(standing, _)| *standing == Value::from(variable))?;
        Some(*value)
    });
    if let Some(value) = entry {
        return Ok(Some(check.checker.rules.writing().written_typed(value)?));
    }
    let answer = check.tokens.frames.last::<CallInWork>().and_then(|call| {
        call.found
            .as_ref()?
            .iter()
            .find(|(position, _)| *position == parameter.position)
            .cloned()
    });
    match answer {
        None => Ok(None),
        Some((_, crate::call::Answer::Held(held))) => written(check, &held).map(Some),
        Some((_, crate::call::Answer::Fact(value))) => {
            Ok(Some(check.checker.rules.writing().written_typed(value)?))
        }
        // A hole the contradiction decides where the call stands, so a
        // step after it reads a token and no unknown; where what its type
        // leaves open is not fixed yet, at the end of the statement or of
        // the definition.
        Some((_, crate::call::Answer::Refuted(at))) => {
            let type_ = at.unwrap_or(parameter.expected.type_());
            let asked = check.typing().as_type(type_)?;
            let typed = contradiction_answers(&mut check.searching(), node, asked)?;
            crate::call::checked::checked(check, node, typed, parameter.expected).map(Some)
        }
        Some((_, crate::call::Answer::Built)) => built(check, node, parameter.expected)?
            .map(Some)
            .ok_or_else(|| no_value(check, node)),
        Some((_, crate::call::Answer::Moved(token))) => {
            moved_token(check, node, token, parameter.expected).map(Some)
        }
        Some((_, crate::call::Answer::Deferred { held, on })) => {
            crate::waits::waiting::deferred_here(check, node, parameter.expected, held, on)
                .map(Some)
        }
        Some((_, crate::call::Answer::AtItsStatementEnd { moves })) => {
            let later = path_index::later(check.checker);
            let stands = later.clone();
            let type_ = parameter.expected.type_();
            let (request, typed) = luminus_checker_unification::unify::unknown_at(
                check.checker(),
                parameter.expected,
                at_node(node),
                Purpose::Token {
                    name,
                    later,
                    default: match parameter.default {
                        luminus_rules::DefaultShape::Given(default) => Some(default),
                        luminus_rules::DefaultShape::Written
                        | luminus_rules::DefaultShape::Found => None,
                    },
                    mark: parameter.mark,
                    moves,
                },
            )?;
            // A token whose type is not known yet claims what it may come
            // to; a fact is copied, and claims nothing. One whose moves have
            // a place claimed it with them.
            if moves.is_none() && !is_fact(&mut check.asking(), type_)? {
                claimed_by_type(check, type_, request, &stands)?;
            }
            Ok(Some(typed))
        }
    }
}

/// Finds the constructor of a name among those of the type expected. It
/// stands apart from `construct`, which nests once for each level of a
/// value written with constructors, so that the frame of that walk holds
/// none of this.
#[inline(never)]
// tidy(decides shape): an unknown type expected of a constructor is its own error, LUS2014
pub fn constructing(
    check: &mut Tokens<'_, '_>,
    node: Node,
    expected: Value,
    which: Which,
) -> Stopping<Constructing> {
    let statement = check.checker.here.statement();
    let written = match which {
        Which::Name(name) => name.map(|name| statement.text(name)),
        Which::Only | Which::Numbered(_) => None,
    };
    let weak = check.checker.rules.converting().weak_head(expected)?;
    let (shape, _) = check.typing().shape(weak)?;
    let (mentioned, parameters) = match shape {
        Shape::Rigid(mentioned, parameters) => (mentioned, parameters),
        Shape::Unknown { .. } => {
            return Err(check.checker.error(
                Code::ConstructorWithoutType,
                at_node(node),
                Message::new(""),
            ));
        }
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Tuple(_)
        | Shape::Constructed(..)
        | Shape::Local(_)
        | Shape::Neutral(_)
        | Shape::Literal(_) => {
            return Err(unknown_constructor(
                check.checker,
                node,
                written,
                &[],
                expected,
            ));
        }
    };
    let Some(constructors) = check
        .checker
        .members
        .constructors(mentioned.block, mentioned.member)
        .map(<[Constructor]>::to_vec)
    else {
        // A declared former: no constructor, and no value of every
        // entry left out.
        return Err(match which {
            Which::Only => no_value(check, node),
            Which::Name(_) | Which::Numbered(_) => {
                unknown_constructor(check.checker, node, written, &[], expected)
            }
        });
    };
    let number = match which {
        Which::Name(_) => Constructor::numbered(&constructors, written),
        Which::Only => alone(check, weak)?,
        Which::Numbered(number) => number.item(&constructors).map(|_| number),
    };
    let Some(number) = number else {
        return Err(match which {
            Which::Name(_) | Which::Numbered(_) => {
                unknown_constructor(check.checker, node, written, &constructors, expected)
            }
            Which::Only => no_value(check, node),
        });
    };
    let constructor = number
        .item(&constructors)
        .ok_or(luminus_rules::Wrong::malformed())?;
    check
        .checker
        .may_write(address(mentioned.block), constructor, at_node(node))?;
    // The parameters of the type come from the type expected; its
    // indices are what the constructor gives.
    let count = check
        .typing()
        .fields_at(expected, number)?
        .map_or(0, |telescope| telescope.given() as usize);

    let target = match mentioned.block {
        None => Target::Own(constructor.member),
        Some(block) => check.checker.rules.import(block, constructor.member),
    };
    let head = check.typing().mention(Fresh::NEW, target)?;
    Ok(Constructing {
        head,
        count,
        parameters,
    })
}

pub fn unknown_constructor(
    check: &mut Checker<'_>,
    node: Node,
    written: Option<&str>,
    constructors: &[Constructor],
    type_: Value,
) -> Stop {
    let type_text = luminus_checker_report::printer::printed(check, type_);
    unknown_constructor_of(check, at_node(node), written, constructors, type_text)
}

/// LUS2024 with the type expected already written.
pub fn unknown_constructor_of(
    check: &mut Checker<'_>,
    at: impl luminus_checker_state::checker::Where,
    written: Option<&str>,
    constructors: &[Constructor],
    type_text: String,
) -> Stop {
    let known: Vec<Named> = constructors
        .iter()
        .map(|constructor| match &constructor.name {
            Some(name) => text(&format!(".{name}")),
            None => text(&format!("the constructor of `{type_text}`")),
        })
        .collect();
    let message = match (written, known.is_empty()) {
        (_, true) => Message::new(
            "the type expected here, `{type}`, has no constructor to build its value with: \
             it is no `type` known here, or a `type` of no constructor",
        ),
        (Some(_), false) => Message::new(
            "`{type}` has no constructor `.{name}`; its constructors are {constructors}",
        ),
        (None, false) => Message::new(
            "`{type}` has no constructor with no name; its constructors are {constructors}",
        ),
    };
    check.error_found_by(
        Code::UnknownConstructor,
        "syntax.md#application",
        at,
        message
            .with("type", text(&type_text))
            .with("name", text(written.unwrap_or("")))
            .with("constructors", Named::List(known)),
    )
}

/// The tuple of a some-type whose value `value` writes, given the type
/// the value has there: each parameter left out is found from it.
pub fn through<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    expected: Expected,
    count: usize,
    value: impl FnOnce(&mut L, Expected) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let mut value = Some(value);
    crate::call::checked::tupled(check, expected, count, |check, parameter| {
        if parameter.position + 1 < count {
            return Ok::<_, Stop>(
                unknown_at(
                    check.checker(),
                    parameter.expected,
                    at_node(node),
                    Purpose::Made,
                )?
                .1,
            );
        }
        let value = value.take().ok_or(luminus_rules::Wrong::FieldCount)?;
        let typed = value(check, parameter.expected)?;
        checked(&mut check.tokens(), node, typed, parameter.expected)
    })
}

/// A body with no value where the hypotheses in scope contradict
/// (`language/syntax.md`, A branch that contradicts): the `match` with no
/// branch on a hole of `Empty` the contradiction decides where it stands
/// (`luminus_checker_search`, `driver.rs`), written by the rule of a `match`, so the count reads
/// that the path ends there and excuses what it leaves, as the walk
/// of a finished term of the finished term reads it. In a branch for a constructor
/// unification leaves out, whose hypotheses contradict, the hole may be
/// decided only at the end of the statement, as the binder of `absurd()`
/// is: `dead` says the body is in such a branch. None elsewhere.
pub fn refuted_body(
    check: &mut Tokens<'_, '_>,
    node: Node,
    expected: Expected,
    dead: bool,
) -> Stopping<Option<Typed>> {
    use luminus_checker_state::checker::Tried;
    let Some(empty) = check.checker.members.offered(Role::Empty) else {
        return Ok(None);
    };
    let empty = luminus_checker_state::roles::role_mention(check.checker, empty)?;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let asked = check.typing().as_expected(&empty)?;
        let (hole, proof) = unknown_at(check.checker(), asked, at_node(node), Purpose::Hole)?;
        let empty_type = asked.type_();
        let decided = luminus_checker_search::driver::contradicted(
            &mut check.searching(),
            hole,
            empty_type,
            at_node(node),
        )?;
        if !decided && !dead {
            return Ok(Tried::GivenUp(()));
        }
        let subject = check.checker.rules.counting().subject();
        let proof = crate::call::checked::inferred_here(&mut check.checker.rules, proof)?;
        let asking = check
            .typing()
            .eliminate(Fresh::NEW, proof, &subject, Vec::new(), false)?;
        let mut step: luminus_rules::SplitStep<luminus_rules::OfMatch> = asking.answer(
            &mut check.typing(),
            luminus_rules::Motive::Constant(expected),
        )?;
        loop {
            step = match step {
                luminus_rules::SplitStep::AsksHypothesis(asking) => {
                    let stated = crate::search::motives::stated(check, node, &asking.hypothesis())?;
                    asking.answer(&mut check.typing(), stated)?
                }
                luminus_rules::SplitStep::Waits(waiting) => {
                    luminus_checker_unification::unify::answered(&mut check.asking(), *waiting)??
                }
                luminus_rules::SplitStep::Ends(luminus_rules::MatchEnds::Typed(typed)) => {
                    return Ok(Tried::Kept(typed));
                }
                luminus_rules::SplitStep::AsksBranch(_) | luminus_rules::SplitStep::Ends(_) => {
                    return Err(luminus_rules::Wrong::malformed().into());
                }
            };
        }
    })?;
    Ok(match tried {
        Tried::Kept(typed) => Some(typed),
        Tried::GivenUp(()) => None,
    })
}

/// The error of a block with no value where the type expected has no
/// value with every entry left out.
pub fn no_value(check: &mut Tokens<'_, '_>, node: Node) -> Stop {
    // Blocks asks it, but where a loop asks what its `break` gives.
    let place = check.checker.here.place(at_node(node));
    let section = check
        .checker
        .here
        .check_asked_at(place)
        .unwrap_or("syntax.md#blocks");
    check.checker.error_found_by(
        Code::BlockHasNoValue,
        section,
        at_node(node),
        Message::new(""),
    )
}

/// Which constructor of the type expected a value is written with.
#[derive(Clone, Copy)]
pub enum Which {
    /// The one of that name, or the one with no name.
    Name(Option<Name>),
    /// The only one the type has: what a block with no value gives.
    Only,
    /// The one of that number: what a literal of the type stands for.
    Numbered(luminus_rules::terms::ConstructorNumber),
}

/// The constructor a value is written with, found in the type expected.
pub struct Constructing {
    /// The mention of the constructor.
    pub head: Typed,
    /// How many of its binders are parameters of the type.
    pub count: usize,
    /// The arguments of the type expected, which give those parameters.
    pub parameters: Option<luminus_rules::Arguments>,
}

/// The value of a type with every entry left out (`language/syntax.md`,
/// Blocks): the tuple, each field found as a binder left out is, or the
/// one constructor of a `type` at the parameters the type gives, each
/// field so; in a branch no value reaches, a tuple is the refutation of
/// the branch. What a block with no value is where a type is expected
/// (`luminus_checker`, `block.rs`, `block_value`), and what the search builds of
/// a type no token answers (`lib.rs`, `buildable`). None where
/// the type is neither. O(the fields) beside what each costs.
// tidy(decides shape): the value of a tuple type or of a `type` of one constructor with every entry
// left out
pub fn built(
    check: &mut Tokens<'_, '_>,
    node: Node,
    expected: Expected,
) -> Stopping<Option<Typed>> {
    let weak = check
        .checker
        .rules
        .converting()
        .weak_head(expected.type_())?;
    match check.typing().shape(weak)? {
        (Shape::TupleType, weak) => {
            let dead = check.tokens.unreached > 0;
            if dead && let Some(typed) = refuted_body(check, node, expected, true)? {
                return Ok(Some(typed));
            }
            let telescope = check.typing().open(weak)?;
            let signs = check.checker.rules.converting().signature(&telescope)?;
            let fields = vec![None; signs.len()];
            fill_and_tuple(
                check,
                node,
                expected,
                (Some(telescope), &signs),
                &fields,
                &mut no_entry,
            )
            .map(Some)
        }
        (Shape::Rigid(..), _) if alone(check, weak)?.is_some() => {
            constructed(check, node, expected).map(Some)
        }
        _ => Ok(None),
    }
}

/// The one constructor of the type expected with every field left out:
/// the parameters of the type are those the type expected gives. A
/// some-type is the one tuple type a constructor goes through
/// (`through`).
pub fn constructed(check: &mut Tokens<'_, '_>, node: Node, expected: Expected) -> Stopping<Typed> {
    if let Some(count) = crate::moves::mend::pieces::fields(check.checker(), expected.type_())? {
        return through(check, node, expected, count, |check, asked| {
            check.nested(|check| constructed(check, node, asked))
        });
    }
    let Constructing {
        head,
        count,
        parameters,
    } = constructing(check, node, expected.type_(), Which::Only)?;
    let declared = head.type_();
    if luminus_checker_unification::shapes::kind(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        declared,
    )? != luminus_checker_unification::shapes::Kind::FunctionType
    {
        return checked(check, node, head, expected);
    }
    let telescope = check.checker.rules.converting().telescope(declared)?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let subject = check.checker.rules.counting().subject();
    let count_all = signs.len();
    let mut left_out_at = vec![parameters.is_none(); count.min(count_all)];
    left_out_at.resize(count_all, true);
    let last = crate::call::given_last(&mut check.asking(), &telescope, &left_out_at, &[])?;
    let head = crate::call::checked::inferred_here(&mut check.checker.rules, head)?;
    let step = check.typing().call(Fresh::NEW, head, &subject, count_all)?;
    let built = crate::call::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        match parameters.filter(|_| position < count) {
            Some(parameters) => {
                let value = check
                    .checker
                    .rules
                    .converting()
                    .argument_at(parameters, position as u32)?;
                Ok(Answer::Given(
                    luminus_checker_unification::unify::written_back(
                        &mut check.asking(),
                        value,
                        parameter.expected,
                    )?,
                ))
            }
            None => left_out(check, node, parameter, &signs[position]),
        }
    })?;
    checked(check, node, built, expected)
}
