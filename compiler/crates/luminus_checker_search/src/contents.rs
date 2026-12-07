//! `Full(content)`, `Filled(value)` and `FilledCells(cells)`: what a read
//! asks of the cell it reads (`language/proofs.md`, `Full` and `Filled`;
//! `language/memory.md`, `Access`).
//!
//! Each is a goal with its decider (`table.rs`), which reads the type,
//! then the value, and asks every question as a part of its goal
//! (`Goal::named_part`), under the goal's hypotheses: a branch of cases
//! and a binder opened among them. What a decider does not prove, the
//! driver asks of the rules the library states of the goal's head
//! (`Gives`, `conditional.rs`): `content_at` of filled cells below their
//! length, and `append`, `replicate`, `take`, `drop`, `update` and
//! `contents` of cells, each with its conditions.
//!
//! - `Full(content)`: a content `.Initialized(v)` is the one constructor
//!   of `Full` at `v`, with `Filled(v)` a part. A content that is no
//!   constructor as it stands, as a cell read off a list of contents,
//!   is first brought to one by the closure with the rules of Contents
//!   (`equality/rounds.rs`, `constructed`; `language/proofs.md`, Contents), and
//!   the proof cast along the equation of the two goals, a part the
//!   closure proves. Dafny reads a cell of a sequence the same way, by
//!   the axioms of `Seq#Index` over each function that builds one.
//! - `Filled(v)`: a fact in scope, or `Solid` of the type at `v`; an
//!   array, whose `Filled` computes to `FilledCells` of its cells
//!   (`luminus_layout`, `rep.rs`), that a part, and nothing else of the
//!   type, since its value is the list of its cells; a type whose layout
//!   holds no array, `has_array(layout(T)) == .No` a part, by
//!   `value_without_array_is_filled`; a value in hand by `held`, which
//!   the rules take of a value in hand alone (`Check::in_hand`); a
//!   record, a tuple or a
//!   `type` of several constructors at one of them whose layout
//!   computes, field by field (`by_fields`): the goal computes to a tuple
//!   of a pair for each link of the layout with bytes, `rep` of the value
//!   to the tuple of `rep(T_i, x_i)` of those fields, each `Filled(T =
//!   T_i, x_i)` a part, and the proof the tuple of their proofs along the
//!   links, which the rules check against the goal as it computes; at
//!   `Unaligned(U)`, `Filled(T = U, unpack(v))` a part, which the goal
//!   computes to.
//! - `FilledCells(cells)`: a fact; the cells of an array in hand by
//!   `held`; a list written out, read in a loop to the first rest that is
//!   no constructor, each cell `.Initialized(x)` with `Filled(x)` a part
//!   and the rest a part, folded by `prepend_keeps_cells_filled`.
//!
//! A content `.Uninitialized`, and one not shown full, is LUS4005. The
//! rules check the term written as any term.
//!
//! **The length of an array** (`language/memory.md`, The length of a
//! content). Each `length` that decided arithmetic reads as an atom, of
//! a list whose type is an `Array(T, n)`, is `n` by `array_length`, a
//! hypothesis the checker states. The length of a list a function of
//! the library gives is read by the rules of computation the library
//! states (`conditional.rs`, and conversion for those with no
//! condition).
//!
//! Time: O(the hypotheses) for a fact, beside the weak heads of the type
//! and of the content; a content no constructor as it stands, two
//! searches of the closure, one that finds the constructor and the part
//! that proves the equation; a list written out, O(its cells) parts in a loop;
//! a record, O(the links of its layout) parts in a loop, beside the weak
//! heads of the goal and of `rep` at each link; a step of a length, O(1)
//! beside the reading of `array_length`.

use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::Reads;
use luminus_rules::{ProofPart, ProofStep, StandsFor, Value};

use luminus_diagnostics::{Code, Message};

use crate::answer::{Answer, Failure, Proof};
use crate::goal::Goal;
use crate::view::Searching;
use luminus_checker_asking::library::offered_applied;
use luminus_checker_state::checker::{Reading as _, Stopping};
use luminus_names::role_table::Role;

/// The decider of `Full(content)` (`table.rs`): a content
/// `.Initialized(v)`, as it stands or as the closure brings it to one, is
/// the constructor of `Full` at `v` with `Filled(v)` a part. Any other
/// content is the rules' (`Gives`).
pub(crate) fn full(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(full) = check.checker.members.offered(Role::Full) else {
        return Ok(Answer::NotMine);
    };
    let Some((asked, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        goal.type_(),
    )?
    else {
        return Ok(Answer::NotMine);
    };
    if !full.is(asked.block, asked.member) || arguments.count() != 2 {
        return Ok(Answer::NotMine);
    }
    let held = check.checker.rules.converting().argument_at(arguments, 0)?;
    let content = check.checker.rules.converting().argument_at(arguments, 1)?;
    // A content that waits is decided when what fixes it is found.
    if let Some(on) = check.checker.rules.converting().waits_on(content)? {
        return Ok(Answer::Waits(on));
    }
    // A content that is no constructor as it stands, a cell read off a
    // list of contents, is brought to one by the closure with the rules
    // of Contents (`language/proofs.md`, Contents), and the proof cast
    // along the equation of the two goals, which the closure proves.
    let (value, mut brought) = match initialized_value(&mut check.asking(), content)? {
        Some(value) => (value, None),
        None => {
            // `Full`'s row names `Content`.
            let of = check.checker.members.proved(Role::Content, Role::Full)?;
            let of = luminus_checker_asking::library::applied(&mut check.asking(), of, &[held])?;
            match crate::equality::constructed(check, goal, of, content)? {
                crate::equality::Constructed::Found(found, conditions) => {
                    match initialized_value(&mut check.asking(), found)? {
                        Some(value) => (value, Some((found, conditions))),
                        None => return Ok(not_full()),
                    }
                }
                crate::equality::Constructed::None => return Ok(not_full()),
                crate::equality::Constructed::Stopped(budget) => {
                    return Ok(Answer::Fails(Failure::Stopped(budget)));
                }
            }
        }
    };
    let Some(asked) = offered_applied(&mut check.asking(), Role::Filled, &[held, value])? else {
        return Ok(Answer::NotMine);
    };
    // The proofs of the conditions the value found names come first.
    let mut steps = match &mut brought {
        Some((_, conditions)) => std::mem::take(conditions),
        None => Vec::new(),
    };
    let filled = match goal.named_part(check, asked, &[], &mut steps)? {
        Ok(filled) => filled,
        Err(answer) => return Ok(failed(answer)),
    };
    let Some(constructor) = full
        .constructors(&check.checker.members)
        // A type of one constructor: `Full` and `Equal`.
        .and_then(|constructors| match constructors {
            [only] => Some(only.member),
            _ => None,
        })
    else {
        return Ok(Answer::NotMine);
    };
    let constructor = full.of_its_block(check.checker, constructor);
    let proof = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(constructor),
        &[held, value, filled],
    )?
    .0;
    let Some((found, _)) = brought else {
        return Ok(proved(steps, proof));
    };
    let former = full.target(check.checker);
    let (built, sort) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(former),
        &[held, found],
    )?;
    let Some(equation) = offered_applied(
        &mut check.asking(),
        Role::Equal,
        &[sort, built, goal.type_()],
    )?
    else {
        return Ok(Answer::NotMine);
    };
    let same = match goal.named_part(check, equation, &[], &mut steps)? {
        Ok(same) => same,
        Err(answer) => return Ok(failed(answer)),
    };
    Ok(Answer::Proved(Proof {
        steps,
        result: ProofPart::Cast {
            from: Box::new(ProofPart::Value(built)),
            to: Box::new(ProofPart::Value(goal.type_())),
            proof: Box::new(ProofPart::Value(same)),
            value: Box::new(ProofPart::Value(proof)),
        },
    }))
}

/// The decider of `Filled(value)` (`table.rs`): a fact, `Solid` of the
/// type, a type that holds no array, the cells of an array, a value in
/// hand, a record field by field.
pub(crate) fn filled_goal(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(read) = luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        goal.type_(),
        &[Role::Filled],
    )?
    else {
        return Ok(Answer::NotMine);
    };
    let [held, value] = read[..] else {
        return Ok(Answer::NotMine);
    };
    for part in [held, value] {
        if let Some(on) = check.checker.rules.converting().waits_on(part)? {
            return Ok(Answer::Waits(on));
        }
    }
    let asked = goal.type_();
    if let Some(fact) = goal.hypothesis_of(check, asked)? {
        return Ok(Answer::Proved(Proof::value(fact)));
    }
    if let Some(solid) = offered_applied(&mut check.asking(), Role::Solid, &[held])?
        && let Some(every) = goal.hypothesis_of(check, solid)?
    {
        return Ok(Answer::Proved(Proof::value(
            check.checker.rules.converting().instance(every, &[value])?,
        )));
    }
    if let Some(found) = check
        .checker
        .rules
        .converting()
        .one_value(asked)
        .refused_as_none()?
        .flatten()
    {
        return Ok(Answer::Proved(Proof::value(found)));
    }
    let mut steps = Vec::new();
    // An array: its cells, which `Filled` at the array computes to, or a
    // value in hand. Its value is the list of its cells
    // (`language/memory.md`, Arrays), which no lemma of a type with no
    // array and no reading field by field is of (`language/proofs.md`,
    // `Filled`).
    if let Some(element) = array_element(&mut check.asking(), held)? {
        if let Some(cells) =
            offered_applied(&mut check.asking(), Role::FilledCells, &[element, value])?
        {
            match goal.named_part(check, cells, &[], &mut steps)? {
                Ok(proof) => return Ok(proved(steps, proof)),
                Err(Answer::Waits(on)) => return Ok(Answer::Waits(on)),
                Err(answer) => {
                    if let Some(proof) = held_value(check, held, value, asked)? {
                        return Ok(Answer::Proved(Proof::value(proof)));
                    }
                    return Ok(failed(answer));
                }
            }
        }
        return Ok(match held_value(check, held, value, asked)? {
            Some(proof) => Answer::Proved(Proof::value(proof)),
            None => not_full(),
        });
    }
    // By the type: a layout that holds no array, `has_array(layout(T))
    // == .No` a part.
    match by_lemma(
        check,
        goal,
        Role::ValueWithoutArrayIsFilled,
        &[held, value],
        &mut steps,
    )? {
        Ok(proof) => return Ok(proved(steps, proof)),
        Err(Answer::Waits(on)) => return Ok(Answer::Waits(on)),
        Err(_) => {}
    }
    steps.clear();
    if let Some(proof) = held_value(check, held, value, asked)? {
        return Ok(Answer::Proved(Proof::value(proof)));
    }
    // A record, a tuple, a value at `Unaligned(U)`: field by field.
    Ok(match by_fields(check, goal, held, value, &mut steps)? {
        Ok(proof) => proved(steps, proof),
        Err(Answer::NotMine) => not_full(),
        Err(answer) => failed(answer),
    })
}

/// `Filled` of a value field by field (`language/proofs.md`, `Filled`):
/// where `T` is `Unaligned(U)`, `Filled(T = U, unpack(value))`, which the
/// goal computes to; where the layout of `T` computes to a record, the
/// goal computes to a tuple, a pair for each link of the layout with
/// bytes and `Unit` at its end, and `rep` of the value to the tuple of
/// `rep(T_i, x_i)` of each field with bytes, read off the value by
/// projection or off its constructor. Each field is then
/// `Filled(T = T_i, x_i)`, a part of the goal, whatever proves it; the
/// proof is the tuple of the parts' proofs along the links, which the
/// rules check against the goal as it computes. `NotMine` where the
/// layout does not compute to a record, as at a type not known.
/// O(the links), each a part.
// tidy(as_it_stands): the record `rep` gives, at its weak head: a value that is no tuple is not
// this decider's (a finding: where it is an unknown the decider could wait)
fn by_fields(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    held: Value,
    value: Value,
    steps: &mut Vec<ProofStep>,
) -> Stopping<Result<Value, Answer>> {
    if let Some(read) = luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        held,
        &[Role::Unaligned],
    )? && let [inner] = read[..]
    {
        let Some(unpacked) = offered_applied(&mut check.asking(), Role::Unpack, &[inner, value])?
        else {
            return Ok(Err(Answer::NotMine));
        };
        let Some(asked) = offered_applied(&mut check.asking(), Role::Filled, &[inner, unpacked])?
        else {
            return Ok(Err(Answer::NotMine));
        };
        return goal.named_part(check, asked, &[], steps);
    }
    let Some(rep) = offered_applied(&mut check.asking(), Role::Rep, &[held, value])? else {
        return Ok(Err(Answer::NotMine));
    };
    let mut reps = check.checker.rules.converting().weak_head(rep)?;
    // A type of several constructors, at one of them: `rep` is the record
    // of that constructor inside the sides of the choices before it, and
    // the goal computes through them to `Filled` of that record.
    while let Some(inside) = side_of_choice(&mut check.asking(), reps)? {
        reps = check.checker.rules.converting().weak_head(inside)?;
    }
    let mut asked = check.checker.rules.converting().weak_head(goal.type_())?;
    let mut links = Vec::new();
    while luminus_checker_asking::shapes::kind(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        asked,
    )? == luminus_checker_asking::shapes::Kind::TupleType
    {
        if reps.as_it_stands().tuple().is_none() {
            return Ok(Err(Answer::NotMine));
        };
        let Some((fields, _)) = luminus_checker_report::printer::field_signs(check.checker, asked)?
        else {
            return Ok(Err(Answer::NotMine));
        };
        let (2, Some(mut telescope)) = (fields.count, fields.telescope) else {
            return Ok(Err(Answer::NotMine));
        };
        let field_rep = check.checker.rules.field_of(reps, 0)?;
        let Some(read) = luminus_checker_asking::library::library_call(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            field_rep,
            &[Role::Rep],
        )?
        else {
            return Ok(Err(Answer::NotMine));
        };
        let [field_type, field] = read[..] else {
            return Ok(Err(Answer::NotMine));
        };
        let Some(field_goal) =
            offered_applied(&mut check.asking(), Role::Filled, &[field_type, field])?
        else {
            return Ok(Err(Answer::NotMine));
        };
        let head = match goal.named_part(check, field_goal, &[], steps)? {
            Ok(head) => head,
            Err(answer) => return Ok(Err(answer)),
        };
        match luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, head)
        {
            Ok(()) => {}
            Err(
                luminus_rules::Refusal::Wrong(luminus_rules::Wrong::Unfitted)
                | luminus_rules::Refusal::Differs(luminus_rules::Wrong::Unfitted, _),
            ) => return Ok(Err(Answer::NotMine)),
            Err(refusal) => return Err(refusal.into()),
        }
        let tail = check.checker.rules.converting().parameter(&telescope)?;
        links.push((asked, head));
        asked = check.checker.rules.converting().weak_head(tail)?;
        let rest = check.checker.rules.field_of(reps, 1)?;
        reps = check.checker.rules.converting().weak_head(rest)?;
    }
    let Some(mut proof) = check
        .checker
        .rules
        .converting()
        .one_value(asked)
        .refused_as_none()?
        .flatten()
    else {
        return Ok(Err(Answer::NotMine));
    };
    for (pair, head) in links.into_iter().rev() {
        proof = luminus_checker_asking::unify::tuple_at(&mut check.asking(), pair, &[head, proof])?;
    }
    Ok(Ok(proof))
}

/// What a side of a choice of `rep` holds: the value of an `.Ok`, or the
/// reason of an `.Error`, of the `Result` the prelude plays; none for any
/// other value.
fn side_of_choice(check: &mut Asking<'_, '_>, value: Value) -> Stopping<Option<Value>> {
    let Some(result) = check.checker.members.offered(Role::Result) else {
        return Ok(None);
    };
    let Some(sides) = result.constructors(&check.checker.members) else {
        return Ok(None);
    };
    let sides: Vec<_> = sides.iter().map(|side| side.member).collect();
    Ok(
        match luminus_checker_asking::shapes::called(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            value,
        )? {
            // The two types of the `Result`, then what the side holds.
            Some((written, Some(fields)))
                if sides.contains(&written.member)
                    && result.in_block(written.block)
                    && fields.count() == 3 =>
            {
                Some(check.checker.rules.converting().argument_at(fields, 2)?)
            }
            _ => None,
        },
    )
}

/// The decider of `FilledCells(cells)` (`table.rs`): a fact, the cells
/// of an array in hand, a list written out.
// tidy(decides type_of_waiting): the array type of cells in hand, which `held` is at
pub(crate) fn filled_cells(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(read) = luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        goal.type_(),
        &[Role::FilledCells],
    )?
    else {
        return Ok(Answer::NotMine);
    };
    let [held, cells] = read[..] else {
        return Ok(Answer::NotMine);
    };
    for part in [held, cells] {
        if let Some(on) = check.checker.rules.converting().waits_on(part)? {
            return Ok(Answer::Waits(on));
        }
    }
    let asked = goal.type_();
    if let Some(fact) = goal.hypothesis_of(check, asked)? {
        return Ok(Answer::Proved(Proof::value(fact)));
    }
    // An array the program has in hand: `held` of it is `Filled` at the
    // array, which is `FilledCells` of its cells by `rep`.
    let cells = check.checker.rules.converting().force(cells)?;
    if let Some(type_) = check.checker.rules.converting().type_of_waiting(cells)?
        && let Some(proof) = held_value(check, type_, cells, asked)?
    {
        return Ok(Answer::Proved(Proof::value(proof)));
    }
    // A list written out: each cell `.Initialized` of a filled value,
    // the rest after the last constructor a part, the proofs folded from
    // the end.
    let mut written = Vec::new();
    let mut rest = cells;
    let mut nil = false;
    loop {
        let weak = check.typing().constructor_written(rest)?;
        let Some((_, Some(fields))) = luminus_checker_asking::shapes::called(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            weak,
        )?
        else {
            break;
        };
        match fields.count() {
            // `.Nil` at its parameter.
            1 => {
                nil = true;
                break;
            }
            3 => {
                let cell = check.checker.rules.converting().argument_at(fields, 1)?;
                let Some(value) = initialized_value(&mut check.asking(), cell)? else {
                    return Ok(not_full());
                };
                let after = check.checker.rules.converting().argument_at(fields, 2)?;
                written.push((value, after));
                rest = after;
            }
            _ => break,
        }
    }
    if written.is_empty() && !nil {
        return Ok(not_full());
    }
    let mut steps = Vec::new();
    let empty = goal_at(&mut check.asking(), held, rest)?;
    let mut proof = if nil {
        match check
            .checker
            .rules
            .converting()
            .one_value(empty)
            .refused_as_none()?
            .flatten()
        {
            Some(proof) => proof,
            None => return Ok(not_full()),
        }
    } else {
        match goal.named_part(check, empty, &[], &mut steps)? {
            Ok(proof) => proof,
            Err(answer) => return Ok(failed(answer)),
        }
    };
    for (value, after) in written.into_iter().rev() {
        let Some(asked) = offered_applied(&mut check.asking(), Role::Filled, &[held, value])?
        else {
            return Ok(Answer::NotMine);
        };
        let here = match goal.named_part(check, asked, &[], &mut steps)? {
            Ok(here) => here,
            Err(answer) => return Ok(failed(answer)),
        };
        let Some((made, _)) = lemma(
            &mut check.asking(),
            Role::PrependKeepsCellsFilled,
            &[held, value, after, here, proof],
        )?
        else {
            return Ok(Answer::NotMine);
        };
        proof = made;
    }
    Ok(proved(steps, proof))
}

/// A proof of its steps and a value.
fn proved(steps: Vec<ProofStep>, value: Value) -> Answer {
    Answer::Proved(Proof {
        steps,
        result: ProofPart::Value(value),
    })
}

/// What a part answered, as the goal's answer: a wait stays one, and any
/// other failure is the content not shown full, with the splits the part
/// named.
fn failed(answer: Answer) -> Answer {
    match answer {
        Answer::Waits(on) => Answer::Waits(on),
        Answer::Fails(failure @ Failure::Stopped(_)) => Answer::Fails(failure),
        Answer::Fails(Failure::Refuted(part)) => match not_full() {
            Answer::Fails(said) => Answer::Fails(part.restated(said)),
            other @ (Answer::Proved(_) | Answer::NotMine | Answer::Waits(_)) => other,
        },
        Answer::Proved(_) | Answer::NotMine => not_full(),
    }
}

/// LUS4005: a content not shown full.
// tidy(decides read_of_cell_not_full): the decider of `Full`, the one answer
fn not_full() -> Answer {
    Answer::Fails(Failure::refuted(
        Code::ReadOfCellNotFull,
        "proofs.md#contents",
        Message::new(
            "the cell is read and its content is not full: write it first, or give `Filled` of its value",
        ),
    ))
}

/// A lemma of the library at the values `given` for its first binders,
/// each binder after them a part of the goal: the lemma applied, or what
/// the first part not proved answered.
fn by_lemma(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    name: Role,
    given: &[Value],
    steps: &mut Vec<ProofStep>,
) -> Stopping<Result<Value, Answer>> {
    let Some(lemma) = check.checker.members.offered(name) else {
        return Ok(Err(Answer::NotMine));
    };
    let target = lemma.target(check.checker);
    let (lemma, type_) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[],
    )?;
    let mut telescope = check.checker.rules.converting().telescope(type_)?;
    let mut arguments = Vec::with_capacity(telescope.count() as usize);
    while telescope.given() < telescope.count() {
        let argument = match given.get(arguments.len()) {
            Some(value) => *value,
            None => {
                let part = check.checker.rules.converting().parameter(&telescope)?;
                match goal.named_part(check, part, &[], steps)? {
                    Ok(proof) => proof,
                    Err(answer) => return Ok(Err(answer)),
                }
            }
        };
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, argument)?;
        arguments.push(argument);
    }
    Ok(Ok(luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Value(lemma),
        &arguments,
    )?
    .0))
}

/// `held` of a value the program has in hand, where `Filled` of it at
/// `type_` is `asked`: compared here, so that the block states the words
/// of `rep` the rules read to see the two as one.
fn held_value(
    check: &mut Searching<'_, '_>,
    type_: Value,
    value: Value,
    asked: Value,
) -> Stopping<Option<Value>> {
    if check
        .checker
        .rules
        .counting()
        .in_hand_value(value, type_)
        .refused_as_none()?
        != Some(true)
    {
        return Ok(None);
    }
    let Some((proof, filled)) = lemma(&mut check.asking(), Role::Held, &[type_, value])? else {
        return Ok(None);
    };
    Ok(check
        .asking()
        .converts_where_it_stands(filled, asked)?
        .then_some(proof))
}

/// The value of a content written `.Initialized(v)`; none for any other.
pub(crate) fn initialized_value(
    check: &mut Asking<'_, '_>,
    content: Value,
) -> Stopping<Option<Value>> {
    let Some(content_role) = check.checker.members.offered(Role::Content) else {
        return Ok(None);
    };
    let initialized = content_role
        .constructors(&check.checker.members)
        .and_then(|constructors| {
            luminus_rules::enumerations::ContentForm::Initialized
                .number()
                .item(constructors)
        })
        .map(|constructor| constructor.member);
    Ok(
        match luminus_checker_asking::shapes::called(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            content,
        )? {
            Some((written, Some(fields)))
                if Some(written.member) == initialized
                    && content_role.in_block(written.block)
                    && fields.count() == 2 =>
            {
                Some(check.checker.rules.converting().argument_at(fields, 1)?)
            }
            _ => None,
        },
    )
}

/// The type of the cells of an `Array(T, n)`; none for any other type.
fn array_element(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<Value>> {
    let Some(array) = check.checker.members.offered(Role::Array) else {
        return Ok(None);
    };
    Ok(
        match luminus_checker_asking::shapes::called(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            type_,
        )? {
            Some((mentioned, Some(arguments)))
                if array.is(mentioned.block, mentioned.member) && arguments.count() == 2 =>
            {
                Some(check.checker.rules.converting().argument_at(arguments, 0)?)
            }
            _ => None,
        },
    )
}

/// `FilledCells(cells)` of a `held`, in the decider of `FilledCells`.
fn goal_at(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    held: Value,
    cells: Value,
) -> Stopping<Value> {
    let filled_cells = check
        .checker
        .members
        .proved(Role::FilledCells, Role::FilledCells)?;
    luminus_checker_asking::library::applied(&mut check.asking(), filled_cells, &[held, cells])
}

/// The equations that step each `length` read as an atom, one step each.
/// `unknowns` are new to the problem, and its reading made two atoms of a
/// sort that convert one (`luminus_conversion`, `reader.rs`, An atom
/// found), so each is stepped once and none is compared here. A `length`
/// is of the `Natural`, so an atom of another sort is none.
pub(crate) fn length_steps(
    check: &mut Asking<'_, '_>,
    unknowns: &[StandsFor],
) -> Stopping<Vec<(Value, Value)>> {
    let mut made = Vec::new();
    for stands in unknowns {
        let StandsFor::Natural(atom) = stands else {
            continue;
        };
        if let Some(step) = length_step(check, *atom)? {
            made.push(step);
        }
    }
    Ok(made)
}

/// The equation that steps `length(list)` of a list that is an array,
/// `array_length`.
// tidy(decides type_of_waiting): the array type of a list whose length is read
fn length_step(check: &mut Asking<'_, '_>, atom: Value) -> Stopping<Option<(Value, Value)>> {
    let Some(length) = luminus_checker_asking::library::library_call(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        atom,
        &[Role::Length],
    )?
    else {
        return Ok(None);
    };
    let [_, list] = length[..] else {
        return Ok(None);
    };
    let list = check.checker.rules.converting().force(list)?;
    // Only a list that waits on a variable is read by the length its
    // array type states.
    let on_a_variable = match list.blocking() {
        luminus_rules::Blocking::OnAVariable(_) => true,
        luminus_rules::Blocking::Whole
        | luminus_rules::Blocking::OnAnUnknown
        | luminus_rules::Blocking::Suspended => false,
    };
    if on_a_variable
        && let Some(type_) = check.checker.rules.converting().type_of_waiting(list)?
        && let Some(array) =
            luminus_checker_asking::library::array_type(&mut check.checker.rules, type_)?
    {
        return lemma(check, Role::ArrayLength, &[array.held, array.length, list]);
    }
    Ok(None)
}

/// A lemma of the library at its arguments, as a hypothesis: the call
/// and its type. Only a lemma declared before the statement in work: a
/// lemma's own proof never steps by itself.
pub(crate) fn lemma(
    check: &mut Asking<'_, '_>,
    name: Role,
    arguments: &[Value],
) -> Stopping<Option<(Value, Value)>> {
    let Some(lemma) = check.checker.members.offered(name) else {
        return Ok(None);
    };
    let target = lemma.target(check.checker);
    luminus_checker_asking::unify::applied(check, luminus_rules::Callee::Member(target), arguments)
        .refused_as_none()
}

/// `.Reflexivity` as a proof of `Equal(of, one, other)`, two values that
/// convert, as a hypothesis.
pub(crate) fn reflexive(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    of: Value,
    one: Value,
    other: Value,
) -> Stopping<Option<(Value, Value)>> {
    let Some(former) = check.checker.members.offered(Role::Equal) else {
        return Ok(None);
    };
    let former = luminus_checker_asking::library::value(&mut check.asking(), former)?;
    let type_ = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Value(former),
        &[of, one, other],
    )?
    .0;
    let Some((mentioned, _)) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        former,
    )?
    else {
        return Ok(None);
    };
    let Some(constructor) = check
        .checker
        .members
        .constructors(mentioned.block, mentioned.member)
        // A type of one constructor: `Full` and `Equal`.
        .and_then(|constructors| match constructors {
            [only] => Some(only.member),
            _ => None,
        })
    else {
        return Ok(None);
    };
    let target = match mentioned.block {
        None => luminus_rules::terms::Target::Own(constructor),
        Some(block) => check.checker.rules.import(block, constructor),
    };
    let proof = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[of, one],
    )?
    .0;
    Ok(Some((proof, type_)))
}
