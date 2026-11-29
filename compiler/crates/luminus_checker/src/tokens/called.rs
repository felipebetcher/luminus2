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

use crate::asking::operands::Operand;
use crate::asking::unify::is_fact;
use crate::asking::unify::unknown_at;
use crate::report::blame::text;
use crate::state::checker::Stop;
use crate::state::checker::Stopping;
use crate::state::checker::address;
use crate::state::checker::node as at_node;
use crate::state::layer::Layer;
use crate::state::path_index;
use crate::state::roles::role_mention;
use crate::state::unknowns::Purpose;
use crate::tokens::CallInWork;
use crate::tokens::checked::Answer;
use crate::tokens::checked::checked;
use crate::tokens::checked::stand_at;
use crate::tokens::in_front::alone;
use crate::tokens::layer::Tokens;
use crate::tokens::moves::written;
use crate::tokens::refuted_arguments;
use crate::tokens::waiting::claimed_by_type;
use crate::tokens::waiting::moved_token;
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
use luminus_rules::Refusal;
use luminus_rules::Shape;
use luminus_rules::Subject;
use luminus_rules::Typed;
use luminus_rules::Value;
use luminus_rules::terms::Target;
use luminus_rules::{Parameter, Sign};
use luminus_syntax::Expression;
use luminus_syntax::Node;
use luminus_syntax::Token;

/// How whoever writes a call walks an operand that is a part of the
/// source against its binder: given the call, the entry, the binder and
/// its sign (`walk/call.rs`, `argument`). A call the search for tokens
/// writes has no such operand (`no_entry`).
pub(crate) type WalkEntry<'e, L> =
    &'e mut dyn FnMut(&mut L, Node, Node, Parameter, &Sign) -> Stopping<Answer>;

/// The walk of an entry of a call that has none: a call the search for
/// tokens writes gives values and parts it walked, never a part of the
/// source, so one is malformed.
pub(crate) fn no_entry<L>(_: &mut L, _: Node, _: Node, _: Parameter, _: &Sign) -> Stopping<Answer> {
    Err(luminus_rules::Wrong::Malformed.into())
}

/// The rule of a call of a function of the library, over operands the
/// checker gives: each fills the binder of its name where it has one
/// and the function a binder so named, the name of a role's binder being
/// the one its expected text writes, and the next binder that writes no
/// default otherwise. A binder none fills is left out, as in a call
/// of the source. An operand that is a part of the source is walked by
/// `entry`.
pub(crate) fn call_written<'s, L: crate::tokens::layer::ReachesTokens<'s>>(
    check: &mut L,
    node: Node,
    function: Typed,
    operands: Vec<(Option<&str>, Operand)>,
    entry: WalkEntry<'_, L>,
) -> Stopping<Typed> {
    let telescope = check.tokens().telescope(function.type_())?;
    let signs = check.tokens().signature(&telescope)?;
    // A role's binders are named as its text names them, which the
    // declaration fits by place (`walk/expected_types.rs`, `fits_expected`); any other
    // function's as it declares them.
    let callee = check.tokens().value(&function)?;
    let texts = match check.tokens().member_alone(callee)? {
        Some(mentioned) => check
            .checker()
            .state
            .played_by(mentioned.block, mentioned.member)
            .and_then(crate::state::roles::binder_names)
            .filter(|names| names.len() == signs.len()),
        None => None,
    };
    let mut filled: Vec<Option<Operand>> = (0..signs.len()).map(|_| None).collect();
    let mut by_position = Vec::new();
    for (name, operand) in operands {
        let named = name.and_then(|name| match &texts {
            Some(texts) => texts.iter().position(|text| *text == Some(name)),
            None => signs
                .iter()
                .position(|sign| sign.name.as_deref() == Some(name)),
        });
        match named.filter(|position| filled[*position].is_none()) {
            Some(position) => filled[position] = Some(operand),
            None => by_position.push(operand),
        }
    }
    let mut by_position = by_position.into_iter();
    for (slot, sign) in filled.iter_mut().zip(&signs) {
        if slot.is_none() && sign.asked == Asked::Written {
            *slot = by_position.next();
        }
    }
    if by_position.next().is_some() {
        return Err(Stop::from(luminus_rules::Wrong::ArgumentCount));
    }
    stand_at(check.tokens(), at_node(node));
    let subject = check.tokens().subject();
    fill_and_call(check, node, function, subject, signs, filled, entry)
}

/// The rule of a tuple whose entries are filled, against the tuple type
/// expected, whose binders `telescope` opened where it is one: each binder
/// its entry, walked by `entry`, or what a tuple that leaves it out gets,
/// and each binder given last what the search gives it. A tuple of the
/// source and the value of a tuple type with every entry left out
/// (`built`) are this one driver. O(the entries) beside what each costs.
pub(crate) fn fill_and_tuple<'s, L: crate::tokens::layer::ReachesTokens<'s>>(
    check: &mut L,
    node: Node,
    expected: Expected,
    (telescope, signs): (Option<luminus_rules::Telescope>, &[Sign]),
    fields: &[Option<Node>],
    entry: WalkEntry<'_, L>,
) -> Stopping<Typed> {
    let last = match telescope {
        Some(telescope) => {
            let left_out = entries_left_out(check.tokens(), fields);
            crate::tokens::given_last(check.tokens(), &telescope, &left_out)?
        }
        None => Vec::new(),
    };
    let step = check.tokens().tuple(Fresh::NEW, expected, signs.len())?;
    crate::tokens::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        match fields[position] {
            Some(given) => entry(check, node, given, parameter, &signs[position]),
            None => left_out(check.tokens(), node, parameter, &signs[position]),
        }
    })
}

/// The rule of a call whose entries are filled: each binder its operand,
/// or what a call that leaves it out gets. An operand that is a part of
/// the source is walked by `entry`.
pub(crate) fn fill_and_call<'s, L: crate::tokens::layer::ReachesTokens<'s>>(
    check: &mut L,
    node: Node,
    function: Typed,
    subject: Subject,
    signs: Vec<luminus_rules::Sign>,
    mut filled: Vec<Option<Operand>>,
    entry: WalkEntry<'_, L>,
) -> Stopping<Typed> {
    let count = signs.len();
    let callee = check.tokens().value(&function)?;
    let telescope = check.tokens().telescope(function.type_())?;
    let left_out: Vec<bool> = filled
        .iter()
        .map(|operand| match operand {
            None | Some(Operand::LeftOut(_)) => true,
            Some(Operand::Node(entry)) => entry_left_out(check.tokens(), Some(*entry)),
            Some(Operand::Walked { .. } | Operand::Value { .. } | Operand::Values { .. }) => false,
        })
        .collect();
    let last = crate::tokens::given_last(check.tokens(), &telescope, &left_out)?;
    let step = check
        .checker()
        .call(Fresh::NEW, function, &subject, count)?;
    crate::tokens::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        // The fuel of a loop that reads a binder given last is given last
        // too.
        if filled[position].is_none()
            && (parameter.last || !crate::tokens::goes_last(check.tokens(), position))
            && let Some(fuel) =
                crate::tokens::fuel::at_call(check.tokens(), callee, &parameter, at_node(node))
        {
            return fuel.map(Answer::from);
        }
        let operand = filled[position].take();
        operand_answer(check, node, operand, parameter, &signs[position], entry)
    })
}

/// What a binder of a call or a field of a tuple the checker writes is
/// given: its operand, walked by `entry` where it is a part of the
/// source, or what stands for it where it is left out.
pub(crate) fn operand_answer<'s, L: crate::tokens::layer::ReachesTokens<'s>>(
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
            stand_at(check.tokens(), at_node(at));
            checked(check.tokens(), at, part, parameter.expected).map(Answer::from)
        }
        Some(Operand::Value { node: at, value }) => {
            stand_at(check.tokens(), at_node(at));
            let type_ = parameter.expected.type_();
            let part = luminus_rules::Typing::part_apart(check, |check| {
                Ok::<_, Stop>(check.tokens().written_operand(value, Some(type_))?)
            })?;
            checked(check.tokens(), at, part, parameter.expected).map(Answer::from)
        }
        Some(Operand::Values { node: at, values }) => {
            stand_at(check.tokens(), at_node(at));
            let count = values.len();
            crate::tokens::checked::tupled(check, parameter.expected, count, |check, field| {
                let part = values[field.position];
                let part =
                    crate::asking::unify::written_back(check.tokens(), part, field.expected)?;
                checked(check.tokens(), at, part, field.expected).map(Answer::from)
            })
            .map(Answer::from)
        }
        None | Some(Operand::LeftOut(_)) => left_out(check.tokens(), node, parameter, sign),
    }
}

/// Whether an entry leaves its binder out: none is written, or `_`,
/// which asks the checker for the binder at this call as `= _` would
/// (`language/syntax.md`, `_` at a call). The one answer, for a call over
/// entries and over operands alike (`fill_and_call`): a token given `_`
/// is then searched for where a token left out is.
pub(crate) fn entry_left_out(check: &Tokens<'_>, entry: Option<Node>) -> bool {
    let statement = check.state.statement();
    entry.is_none_or(|entry| matches!(statement.expression(entry), Expression::Hole))
}

/// Which binders the entries of a call leave out (`entry_left_out`).
pub(crate) fn entries_left_out(check: &Tokens<'_>, filled: &[Option<Node>]) -> Vec<bool> {
    filled
        .iter()
        .map(|&entry| entry_left_out(check, entry))
        .collect()
}

/// What stands for a binder a call leaves out: an unknown of its type,
/// which carries what the end of the statement needs to fill it. A written
/// binder that runs is refused.
pub(crate) fn left_out(
    check: &mut Tokens<'_>,
    call: Node,
    parameter: Parameter,
    sign: &Sign,
) -> Stopping<Answer> {
    let held = if parameter.erased {
        Ok(Held::Ghost)
    } else {
        check.held(parameter.mark, parameter.expected.type_(), Held::Linear)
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
    if crate::tokens::goes_last(check, parameter.position) {
        if !parameter.last {
            let type_ = parameter.expected.type_();
            if matches!(held, Ok(Held::Tracked) | Err(Refusal::Stuck(_)))
                || crate::asking::unify::is_fact(check, type_)?
            {
                crate::tokens::asked_last(check, parameter.position, type_, parameter.mark);
            }
            crate::tokens::asked_empty(check, type_)?;
            return Ok(Answer::Last(call));
        }
        if let Some(found) =
            crate::tokens::called::answered_last(check, call, parameter, name.clone())?
        {
            return Ok(Answer::Given(found));
        }
    }
    let role = match held {
        Ok(Held::Tracked) => Purpose::Token {
            name,
            later: crate::state::path_index::later(check),
            default,
            mark: parameter.mark,
        },
        Ok(Held::Free | Held::Linear) if sign.asked == Asked::Written => {
            return Err(check.state.error(
                Code::WrongNumberOfArguments,
                at_node(call),
                Message::new("`{name}` runs, and no entry gives it")
                    .with("name", Named::Text(name.unwrap_or_default())),
            ));
        }
        // A default on a binder that runs is refused where it is
        // declared.
        Ok(_) => Purpose::Binder {
            name,
            default,
            owed: None,
        },
        Err(Refusal::Stuck(_)) => Purpose::Binder {
            name,
            default,
            owed: (sign.asked == Asked::Written)
                .then_some((parameter.mark, parameter.expected.type_())),
        },
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong.into()),
    };
    let (unknown, typed) =
        crate::asking::unify::unknown_at(check, parameter.expected, at_node(call), role)?;
    // A proposition whose type holds no unknown is answered where it
    // stands, by a hypothesis in scope or a decider; only one whose type
    // holds an unknown waits for the end of its statement, after the
    // tokens (`language/syntax.md`, A proposition left out). So a token
    // the call gives last, whose type reads its proof, is searched for
    // with that proof in scope.
    let type_ = parameter.expected.type_();
    if check.is_proposition(type_)? && !check.holds_unknown(type_)? {
        crate::tokens::stages::answered_where_it_stands(check, unknown)?;
    }
    Ok(Answer::Given(typed))
}

/// Whether a binder is a token of one value, which a call that leaves it
/// out gives last, for the search to find once the call's other
/// arguments are walked.
pub(crate) fn one_token(check: &mut Tokens<'_>, parameter: &Parameter) -> Stopping<bool> {
    if parameter.erased {
        return Ok(false);
    }
    let type_ = parameter.expected.type_();
    match check.class_of(type_) {
        Ok(class) => Ok(class.in_program == luminus_rules::Answer::No
            && class.used_once == luminus_rules::Answer::Yes
            && check.one_value_type(type_)?),
        Err(Refusal::Stuck(_)) => Ok(false),
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong.into()),
    }
}

/// The token for a binder of the call in work given last, asked again:
/// the token the search found, or an unknown where it waits. None where
/// the binder is no token the call asked, which its driver then answers.
pub(crate) fn answered_last(
    check: &mut Tokens<'_>,
    node: Node,
    parameter: Parameter,
    name: Option<String>,
) -> Stopping<Option<Typed>> {
    // A value the search found for it, as the entries of a log.
    let variable = check
        .innermost_given_last()
        .iter()
        .find(|(position, _)| *position == parameter.position)
        .map(|&(_, variable)| variable);
    let entry = variable.and_then(|variable| {
        let call = check.frames.last::<CallInWork>()?;
        let (_, value) = call
            .entries
            .iter()
            .find(|(standing, _)| *standing == variable)?;
        Some(*value)
    });
    if let Some(value) = entry {
        return Ok(Some(check.written_typed(value)?));
    }
    let answer = check.frames.last::<CallInWork>().and_then(|call| {
        call.found
            .as_ref()?
            .iter()
            .find(|(position, _)| *position == parameter.position)
            .cloned()
    });
    match answer {
        None => Ok(None),
        Some((_, crate::tokens::Answer::Held(held))) => written(check, &held).map(Some),
        Some((_, crate::tokens::Answer::Fact(value))) => Ok(Some(check.written_typed(value)?)),
        // A hole the contradiction decides where the call stands, so a
        // step after it reads a token and no unknown; where what its type
        // leaves open is not fixed yet, at the end of the statement or of
        // the definition.
        Some((_, crate::tokens::Answer::Refuted(at))) => {
            let type_ = at.unwrap_or(parameter.expected.type_());
            refuted_arguments(check, node, type_)?;
            let asked = check.as_type(type_)?;
            let (hole, typed) = crate::asking::unify::unknown_at(
                check,
                asked,
                at_node(node),
                Purpose::Hole { owed: None },
            )?;
            if !check.holds_unknown(type_)? {
                crate::search::deciders::contradicted(check, hole, type_, at_node(node))?;
            }
            crate::tokens::checked::checked(check, node, typed, parameter.expected).map(Some)
        }
        Some((_, crate::tokens::Answer::Built)) => built(check, node, parameter.expected)?
            .map(Some)
            .ok_or_else(|| no_value(check, node)),
        Some((_, crate::tokens::Answer::Moved(token, _))) => {
            moved_token(check, node, token, parameter.expected).map(Some)
        }
        Some((_, crate::tokens::Answer::Waits)) => {
            let later = path_index::later(check);
            let stands = later;
            let type_ = parameter.expected.type_();
            let (request, typed) = crate::asking::unify::unknown_at(
                check,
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
                },
            )?;
            // A token whose type is not known yet claims what it may come
            // to; a fact is copied, and claims nothing.
            if !is_fact(check, type_)? {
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
pub(crate) fn constructing(
    check: &mut Tokens<'_>,
    node: Node,
    expected: Value,
    which: Which,
) -> Stopping<Constructing> {
    let statement = check.state.statement();
    let written = match which {
        Which::Name(name) => name.map(|name| statement.token_text(name)),
        Which::Only | Which::Numbered(_) => None,
    };
    let weak = check.weak_head(expected)?;
    let (shape, _) = check.shape(weak)?;
    let (mentioned, parameters) = match shape {
        Shape::Rigid(mentioned, parameters) => (mentioned, parameters),
        Shape::Unknown { .. } => {
            return Err(check.state.error(
                Code::ConstructorWithoutType,
                at_node(node),
                Message::new(""),
            ));
        }
        _ => return Err(unknown_constructor(check, node, written, &[], expected)),
    };
    let Some(constructors) = check
        .state
        .constructors(mentioned.block, mentioned.member)
        .map(<[Constructor]>::to_vec)
    else {
        // A declared former: no constructor, and no value of every
        // entry left out.
        return Err(match which {
            Which::Only => no_value(check, node),
            Which::Name(_) | Which::Numbered(_) => {
                unknown_constructor(check, node, written, &[], expected)
            }
        });
    };
    let number = match which {
        Which::Name(_) => constructors
            .iter()
            .position(|constructor| constructor.name.as_deref() == written),
        Which::Only => alone(check, weak)?.map(|number| number as usize),
        Which::Numbered(number) => {
            Some(number as usize).filter(|number| *number < constructors.len())
        }
    };
    let Some(number) = number else {
        return Err(match which {
            Which::Name(_) | Which::Numbered(_) => {
                unknown_constructor(check, node, written, &constructors, expected)
            }
            Which::Only => no_value(check, node),
        });
    };
    let constructor = &constructors[number];
    check
        .state
        .may_write(address(mentioned.block), constructor, at_node(node))?;
    // The parameters of the type come from the type expected; its
    // indices are what the constructor gives.
    let count = check
        .fields_at(expected, number as u32)?
        .map_or(0, |telescope| telescope.given() as usize);

    let target = match mentioned.block {
        None => Target::Own(constructor.member),
        Some(block) => check.rules.import(block, constructor.member),
    };
    let head = check.mention(Fresh::NEW, target)?;
    Ok(Constructing {
        head,
        count,
        parameters,
    })
}

pub(crate) fn unknown_constructor(
    check: &mut Tokens<'_>,
    node: Node,
    written: Option<&str>,
    constructors: &[Constructor],
    type_: Value,
) -> Stop {
    let type_text = crate::report::printer::printed(check, type_);
    unknown_constructor_of(check, node, written, constructors, type_text)
}

/// LUS2024 with the type expected already written.
pub(crate) fn unknown_constructor_of(
    check: &mut Tokens<'_>,
    node: Node,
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
    check.state.error_found_by(
        Code::UnknownConstructor,
        "syntax.md#application",
        at_node(node),
        message
            .with("type", text(&type_text))
            .with("name", text(written.unwrap_or("")))
            .with("constructors", Named::List(known)),
    )
}

/// The tuple of a some-type whose value `value` writes, given the type
/// the value has there: each parameter left out is found from it.
pub(crate) fn through<'s, L: crate::tokens::layer::ReachesTokens<'s>>(
    check: &mut L,
    node: Node,
    expected: Expected,
    count: usize,
    value: impl FnOnce(&mut L, Expected) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let mut value = Some(value);
    crate::tokens::checked::tupled(check, expected, count, |check, parameter| {
        if parameter.position + 1 < count {
            return Ok::<_, Stop>(
                unknown_at(
                    check.tokens(),
                    parameter.expected,
                    at_node(node),
                    Purpose::Made,
                )?
                .1,
            );
        }
        let value = value.take().ok_or(luminus_rules::Wrong::FieldCount)?;
        let typed = value(check, parameter.expected)?;
        checked(check.tokens(), node, typed, parameter.expected)
    })
}

/// A body with no value where the hypotheses in scope contradict
/// (`language/syntax.md`, A branch that contradicts): the `match` with no
/// branch on a hole of `Empty` the contradiction decides where it stands
/// (`search/deciders.rs`), written by the rule of a `match`, so the count reads
/// that the path ends there and excuses what it leaves, as the walk
/// of a finished term of the finished term reads it. In a branch for a constructor
/// unification leaves out, whose hypotheses contradict, the hole may be
/// decided only at the end of the statement, as the binder of `absurd()`
/// is: `dead` says the body is in such a branch. None elsewhere.
pub(crate) fn refuted_body(
    check: &mut Tokens<'_>,
    node: Node,
    expected: Expected,
    dead: bool,
) -> Stopping<Option<Typed>> {
    use crate::state::checker::Tried;
    let Some(empty) = role_mention(check, Role::Empty)? else {
        return Ok(None);
    };
    let tried = crate::state::checker::attempt(check, |check| {
        let asked = check.as_expected(&empty)?;
        let (hole, proof) = unknown_at(check, asked, at_node(node), Purpose::Hole { owed: None })?;
        let empty_type = asked.type_();
        let decided =
            crate::search::deciders::contradicted(check, hole, empty_type, at_node(node))?;
        if !decided && !dead {
            return Ok(Tried::GivenUp(()));
        }
        let subject = check.subject();
        let asking = check.eliminate(Fresh::NEW, proof, &subject, Vec::new(), false)?;
        let mut step: luminus_rules::SplitStep<luminus_rules::OfMatch> =
            asking.answer(check, luminus_rules::Motive::Constant(expected))?;
        loop {
            step = match step {
                luminus_rules::SplitStep::AsksHypothesis(asking) => {
                    let stated = crate::tokens::motives::stated(check, node, &asking.hypothesis())?;
                    asking.answer(check, stated)?
                }
                luminus_rules::SplitStep::Waits(waiting) => {
                    crate::asking::unify::answered(check, *waiting)??
                }
                luminus_rules::SplitStep::Ends(luminus_rules::MatchEnds::Typed(typed)) => {
                    return Ok(Tried::Kept(typed));
                }
                luminus_rules::SplitStep::AsksBranch(_) | luminus_rules::SplitStep::Ends(_) => {
                    return Err(luminus_rules::Wrong::Malformed.into());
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
pub(crate) fn no_value(check: &mut Tokens<'_>, node: Node) -> Stop {
    check.state.error_found_by(
        Code::BlockHasNoValue,
        "syntax.md#blocks",
        at_node(node),
        Message::new(""),
    )
}

/// Which constructor of the type expected a value is written with.
#[derive(Clone, Copy)]
pub(crate) enum Which {
    /// The one of that name, or the one with no name.
    Name(Option<Token>),
    /// The only one the type has: what a block with no value gives.
    Only,
    /// The one of that number: what a literal of the type stands for.
    Numbered(u32),
}

/// The constructor a value is written with, found in the type expected.
pub(crate) struct Constructing {
    /// The mention of the constructor.
    pub(crate) head: Typed,
    /// How many of its binders are parameters of the type.
    pub(crate) count: usize,
    /// The arguments of the type expected, which give those parameters.
    pub(crate) parameters: Option<luminus_rules::Arguments>,
}

/// The value of a type with every entry left out (`language/syntax.md`,
/// Blocks): the tuple, each field found as a binder left out is, or the
/// one constructor of a `type` at the parameters the type gives, each
/// field so; in a branch no value reaches, a tuple is the refutation of
/// the branch. What a block with no value is where a type is expected
/// (`walk/statements.rs`, `block_value`), and what the search builds of
/// a type no token answers (`tokens/mod.rs`, `buildable`). None where
/// the type is neither. O(the fields) beside what each costs.
pub(crate) fn built(
    check: &mut Tokens<'_>,
    node: Node,
    expected: Expected,
) -> Stopping<Option<Typed>> {
    let weak = check.weak_head(expected.type_())?;
    match check.shape(weak)? {
        (Shape::TupleType, weak) => {
            let dead = check.unreached > 0;
            if dead && let Some(typed) = refuted_body(check, node, expected, true)? {
                return Ok(Some(typed));
            }
            let telescope = check.open(weak)?;
            let signs = check.signature(&telescope)?;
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
pub(crate) fn constructed(
    check: &mut Tokens<'_>,
    node: Node,
    expected: Expected,
) -> Stopping<Typed> {
    if let Some(count) = crate::tokens::pieces::fields(check, expected.type_())? {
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
    if crate::asking::shapes::kind(check, crate::asking::shapes::Stands::AsItStands, declared)?
        != crate::asking::shapes::Kind::FunctionType
    {
        return checked(check, node, head, expected);
    }
    let telescope = check.telescope(declared)?;
    let signs = check.signature(&telescope)?;
    let subject = check.subject();
    let count_all = signs.len();
    let mut left_out_at = vec![parameters.is_none(); count.min(count_all)];
    left_out_at.resize(count_all, true);
    let last = crate::tokens::given_last(check, &telescope, &left_out_at)?;
    let step = check.call(Fresh::NEW, head, &subject, count_all)?;
    let built = crate::tokens::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        match parameters.filter(|_| position < count) {
            Some(parameters) => {
                let value = check.argument_at(parameters, position as u32)?;
                Ok(Answer::Given(crate::asking::unify::written_back(
                    check,
                    value,
                    parameter.expected,
                )?))
            }
            None => left_out(check, node, parameter, &signs[position]),
        }
    })?;
    checked(check, node, built, expected)
}
