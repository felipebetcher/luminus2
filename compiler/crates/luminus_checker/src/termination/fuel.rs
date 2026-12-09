//! The fuel of a part that calls itself: its binder, its type and the
//! candidates of its measure.
//!
//! **The candidates** are read in the scope of each definition's type, in
//! the order of `values.md`: for each test `a < b` that a `match` or a
//! binding with `else` takes apart, as written or through a name that
//! stands for it, with a side that does not call it (a side that leaves
//! by `name.break()` does not),
//! `truncated_difference(b, a)`, of their numbers at an unsigned type,
//! where both operands walk where the fuel's type stands (a literal, a
//! binder of the head, a value over them; one that reads a local of the
//! body gives no candidate); then for each written variable or binder of
//! an unsigned type, `natural(x)`; of the `Natural`, `x`; of a `List`,
//! `length(x)`; of another inductive type, `nodes(x)`, which the reading
//! reads on a value written with a constructor (`luminus_rules_conversion`,
//! `depth.rs`).
//!
//! **The fuel's type** is `Accessible(T, less, m)` with the three
//! unknown while the bodies are walked: one measure is `Less` at the
//! `Natural`, and an order the `Lexicographic` of it at nested pairs, one
//! `T` and one `less` for the whole part. Each is solved to what the entry
//! passes, `every_natural_is_accessible` or
//! `natural_first_pairs_are_accessible` over the rest, at the measure
//! (`fitted`).
//!
//! Time: O(the binders of each definition and the tests of its body).
//!
//! tidy(reads_origin): the tests a measure is read from are tried in the order the source writes
//! them

use crate::walk::root::Walking;
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::{Reading as _, Stopping, node as at_node};
use luminus_checker_state::waited::{AnswerOrWait, Waited as _};
use luminus_checker_tokens::call::fuel::{Candidate, Made, type_argument};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::{BinderPart, DefaultPart, DefaultShape, Typed, Value};

/// Whether the library gives a fuel: a run with no prelude gives none,
/// and its loops go down by a list or are refused.
pub(crate) fn available(members: &mut luminus_checker_state::members::Members<'_>) -> bool {
    members.offered(Role::EveryNaturalIsAccessible).is_some()
}

/// The error of a part that goes down by no list where the run gives no
/// fuel: its measure needs the fuel, a role no declaration plays, so it is
/// LUS1004 naming the form (`language/library.md`, Roles); where the run
/// gives one, `otherwise`.
pub(crate) fn none_to_measure(
    checker: &mut luminus_checker_state::checker::Checker<'_>,
    node: luminus_abstract_syntax::Node,
    form: &'static str,
    otherwise: impl FnOnce(
        &mut luminus_checker_state::checker::Checker<'_>,
    ) -> luminus_checker_state::checker::Stop,
) -> luminus_checker_state::checker::Stop {
    match checker.needed(Role::EveryNaturalIsAccessible, at_node(node), form) {
        Err(stop) => stop,
        Ok(_) => otherwise(checker),
    }
}

/// The fuel binder of a join point's type: its type,
/// `Accessible(T, less, m)` with the three unknowns, solved when the body
/// is walked (`fitted`), and what the fuel is made of. `binders` are the
/// locals of the binders before it, each with its name, and `measured`
/// how many of them, the first, a measure may be read of. Called where
/// those binders stand; `node` is the loop or the function, where a
/// refusal is said.
pub(crate) fn binder<'s>(
    check: &mut Walking<'s>,
    node: luminus_abstract_syntax::Node,
    binders: &[(Option<&str>, luminus_rules::Local)],
    measured: usize,
) -> Stopping<(Typed, Made)> {
    let tests = tests_of(check, node);
    let accessible = check
        .checker
        .needed(Role::Accessible, at_node(node), MEASURE)?;
    let subject = check.checker.rules.counting().subject();
    let function = luminus_checker_asking::library::mentioned(check.asking().checker, accessible)?;
    let type_ = luminus_checker_tokens::call::checked::called(
        check,
        function,
        &subject,
        3,
        |check, parameter| {
            Ok::<_, luminus_checker_state::checker::Stop>(
                check
                    .checker
                    .rules
                    .writing()
                    .hole_of(parameter.expected.type_())?
                    .1,
            )
        },
    )?;
    let fuel_type = check.typing().value(&type_)?;
    let fuel_type = check.checker.rules.converting().weak_head(fuel_type)?;
    let mut parts = [None; 3];
    for (position, part) in parts.iter_mut().enumerate() {
        let value = type_argument(&mut check.asking(), fuel_type, position)?
            .ok_or(luminus_rules::Wrong::malformed())?;
        *part = check.checker.rules.converting().unknown_left(value)?;
    }
    let [Some(of), Some(less), Some(measure)] = parts else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let mut candidates = Vec::new();
    for (below, above) in tests {
        if let Some(candidate) = gap(check, node, below, above)? {
            candidates.push(candidate);
        }
    }
    for &(name, local) in binders.iter().take(measured) {
        if let Some(candidate) = candidate(&mut check.asking(), node, name, local)? {
            candidates.push(candidate);
        }
    }
    let _ = (less, measure);
    Ok((
        type_,
        Made {
            scope: of,
            fuel_type,
            candidates,
        },
    ))
}

/// The type of the join point of a function written in a body that
/// calls itself: the function's type with the fuel after its binders,
/// each binder as the function's type writes it, its name, its mark and
/// its default. `names` are the names of the binders, under which the
/// tests of the body are read (`gap`). The answer is the type, what the
/// fuel is made of, and the position of the fuel. O(the binders).
// tidy(drops_error): a binder given its value where the driver enters it, which has no way to stop:
// the rule reads it again, and refuses or waits where it does not fit
pub(crate) fn fueled_type<'s>(
    check: &mut Walking<'s>,
    node: luminus_abstract_syntax::Node,
    type_: Value,
    names: &[Option<&'s str>],
) -> Stopping<(Typed, Made, usize)> {
    let telescope = check.checker.rules.converting().telescope(type_)?;
    let count = telescope.count() as usize;
    let kind = check
        .checker
        .rules
        .converting()
        .telescope_kind(&telescope)
        .refused_as_none()?;
    let depth = check.checker.scope.entries().len();
    let telescope = std::cell::RefCell::new(telescope);
    let mut made = None;
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        count + 1,
        kind.map(luminus_rules::KindStated::Given),
        (None, None),
        |check, position, _| {
            if position == count {
                let binders: Vec<(Option<&str>, luminus_rules::Local)> =
                    check.checker.scope.entries()[depth..]
                        .iter()
                        .map(|entry| (entry.name, entry.local))
                        .collect();
                let (type_, fuel) = binder(check, node, &binders, count)?;
                made = Some(fuel);
                return Ok(BinderPart {
                    name: None,
                    mark: None,
                    constant: false,
                    type_,
                });
            }
            let at = telescope.borrow();
            let shape = check.typing().binder_shape(&at)?;
            let parameter = check.checker.rules.converting().parameter(&at)?;
            drop(at);
            let name = shape.name.map(|name| check.checker.rules.name(&name));
            Ok::<_, luminus_checker_state::checker::Stop>(BinderPart {
                name,
                mark: shape.mark,
                constant: shape.constant,
                type_: check.checker.rules.writing().written_typed(parameter)?,
            })
        },
        |check, position, _, asked| {
            // The fuel is found, as `= _` is: no entry by position
            // reaches it, and a call leaves it out (`at_call`).
            if position == count {
                return Ok(DefaultPart::Found);
            }
            let shape = check.typing().binder_shape(&telescope.borrow())?;
            Ok(match shape.default {
                DefaultShape::Written => DefaultPart::Written,
                DefaultShape::Found => DefaultPart::Found,
                DefaultShape::Given(default) => {
                    let typed = check.checker.rules.writing().written_typed(default)?;
                    DefaultPart::Given(luminus_checker_tokens::call::checked::checked(
                        &mut check.tokens(),
                        node,
                        typed,
                        asked,
                    )?)
                }
            })
        },
        |check, position, local| {
            // A binder stands by its name, so that an operand of a test
            // reads it and not a local of the same name around the
            // function; its type is read off the function's type at it.
            let name = names.get(position).copied().flatten();
            check.checker.scope.enter_marked(name, local, None);
            // Read by the rule again, which refuses or waits where it does
            // not fit.
            #[expect(clippy::let_underscore_must_use, reason = "the rule reads it again")]
            let _ = luminus_checker_asking::unify::give_fitted(
                &mut check.asking(),
                &mut telescope.borrow_mut(),
                local.into(),
            );
        },
        |check, _| {
            let result = check
                .checker
                .rules
                .converting()
                .result(&telescope.borrow())?;
            Ok(check.checker.rules.writing().written_typed(result)?)
        },
    );
    let (typed, _) = typed?;
    let made = made.ok_or(luminus_rules::Wrong::malformed())?;
    Ok((typed, made, count))
}

/// The tests `a < b` of the body of a loop or of a function that a
/// `match` or a binding with `else` takes apart, with a side that does
/// not call it, in the order written: the operands of each, `a` and
/// `b`. A value taken apart is the value it stands for, where it is a
/// name bound to one (`luminus_names`, `blocks.rs`, `Uses::stands_for`),
/// so a test written once and taken apart through a name is one test,
/// where the body computes it. A `loop`, a function or a lambda inside it
/// has tests of its own. O(the nodes of the body).
// tidy(ends): the syntax of the body, a tree, each node once by `walked`
fn tests_of(
    check: &mut Walking<'_>,
    node: luminus_abstract_syntax::Node,
) -> Vec<(luminus_abstract_syntax::Node, luminus_abstract_syntax::Node)> {
    use luminus_abstract_syntax::{Binding, FunctionWritten, Naming, PartWithEnds};
    let statement = check.checker.here.statement();
    let stands_for = &check
        .statement_walk
        .uses(|| luminus_names::blocks::uses(statement))
        .stands_for;
    let taken_apart =
        |value: luminus_abstract_syntax::Node| stands_for.get(&value).copied().unwrap_or(value);
    // The name that calls it, and for a function `self` too.
    let expression = statement.expression(node);
    let (body, name, by_self) = match expression.function() {
        Some(FunctionWritten::Function { label, body, .. }) => (body, label, true),
        Some(FunctionWritten::Lambda { .. } | FunctionWritten::Type { .. }) => return Vec::new(),
        None => match expression.part_with_ends() {
            Some(PartWithEnds::Loop { name, body, .. }) => (body, Some(name), false),
            Some(PartWithEnds::Block { .. } | PartWithEnds::Match { .. }) | None => {
                return Vec::new();
            }
        },
    };
    let name = name.map(|name| statement.text(name));
    // A call is the name followed by its arguments, or `self` followed by
    // them, since every occurrence of `self` or a label is a call
    // (`language/syntax.md`, Termination); `walk.break()` leaves.
    let calls_it = |part: luminus_abstract_syntax::Node| {
        let mut work = vec![part];
        while let Some(at) = work.pop() {
            if let Some((primary, mut postfixes)) = statement.expression(at).operand()
                && match statement.expression(primary).named() {
                    Some(Naming::Name(written)) => Some(statement.text(written)) == name,
                    Some(Naming::SelfValue) => by_self,
                    Some(Naming::SelfType) | None => false,
                }
                && postfixes
                    .next()
                    .is_some_and(|first| statement.postfix(first).call().is_some())
            {
                return true;
            }
            work.extend(statement.children(at));
        }
        false
    };
    // Each test with the node of its value; a test is read where the
    // walk reaches that node, so a name bound to one outside the body
    // gives none.
    let mut found = Vec::new();
    let mut walked = luminus_structures::Set::default();
    let mut work = vec![body];
    while let Some(at) = work.pop() {
        walked.insert(at);
        let expression = statement.expression(at);
        // A function or a lambda inside it has tests of its own.
        if expression.function().is_some() {
            continue;
        }
        match expression.part_with_ends() {
            // So has a `loop`.
            Some(PartWithEnds::Loop { .. }) => continue,
            Some(PartWithEnds::Match {
                scrutinee,
                branches,
            }) => {
                if let Some(test) = less(statement, taken_apart(scrutinee))
                    && branches.clone().any(|branch| !calls_it(branch))
                {
                    found.push((taken_apart(scrutinee), test));
                }
            }
            Some(PartWithEnds::Block { items, .. }) => {
                let items: Vec<luminus_abstract_syntax::Node> = items.collect();
                for (place, &item) in items.iter().enumerate() {
                    if let Some(Binding {
                        value,
                        exits: Some(exits),
                        ..
                    }) = statement.statement(item).binding()
                        && let Some(test) = less(statement, taken_apart(value))
                        && (exits.clone().any(|exit| !calls_it(exit))
                            || !items[place + 1..].iter().any(|rest| calls_it(*rest)))
                    {
                        found.push((taken_apart(value), test));
                    }
                }
            }
            None => {}
        }
        work.extend(statement.children(at));
    }
    // The tests in the order the source writes them, each once.
    found.retain(|(value, _)| walked.contains(value));
    found.sort_by_key(|(value, _)| (statement.origin().start(*value), value.index()));
    found.dedup_by_key(|(value, _)| *value);
    found.into_iter().map(|(_, test)| test).collect()
}

/// The operands of `a < b`, or of `b > a`, where an expression is one.
fn less(
    statement: luminus_abstract_syntax::Statement<'_>,
    node: luminus_abstract_syntax::Node,
) -> Option<(luminus_abstract_syntax::Node, luminus_abstract_syntax::Node)> {
    let operands = match statement.expression(node).operation()? {
        luminus_abstract_syntax::OperationForm::Comparison(operands) => operands,
        luminus_abstract_syntax::OperationForm::Arithmetic(_) => return None,
    };
    let operands: Vec<_> = operands.collect();
    match operands[..] {
        [
            (None, a),
            (Some(luminus_abstract_syntax::Operator::Less), b),
        ] => Some((a, b)),
        [
            (None, b),
            (Some(luminus_abstract_syntax::Operator::Greater), a),
        ] => Some((a, b)),
        _ => None,
    }
}

/// What `b` is above `a` at the head, for a test `a < b`: the truncated
/// difference of the two, of their numbers at an unsigned type. None
/// where an operand does not walk where the fuel's type stands or the
/// two are of no number it reads, a number of no type known there among
/// them.
fn gap(
    check: &mut Walking<'_>,
    node: luminus_abstract_syntax::Node,
    below: luminus_abstract_syntax::Node,
    above: luminus_abstract_syntax::Node,
) -> Stopping<Option<Candidate>> {
    let statement = check.checker.here.statement();
    let text = |node: luminus_abstract_syntax::Node| {
        luminus_checker_report::written::spaced(statement, node)
    };
    let (a_text, b_text) = (text(below), text(above));
    // The type of the test is what an operand that is a name reads, which
    // for a local with a cell is its content; else of the first that
    // walks. The other operand is walked at it.
    let is_name = |node| statement.expression(node).name().is_some();
    let first_below = is_name(below) || !is_name(above);
    let (first, second) = if first_below {
        (below, above)
    } else {
        (above, below)
    };
    let Some((first, type_)) = operand(check, first, None)? else {
        return Ok(None);
    };
    let Some((second, _)) = operand(check, second, Some(type_))? else {
        return Ok(None);
    };
    let (a, b) = if first_below {
        (first, second)
    } else {
        (second, first)
    };
    let type_ = check.checker.rules.converting().weak_head(type_)?;
    // Numbers whose type nothing where the fuel's type stands fixes, as
    // two literals, are of no number the fuel reads: the test gives no
    // candidate, and its walk in the body is read as any other.
    let numeric = match check
        .checker
        .rules
        .converting()
        .numeric(type_)
        .refused_as_none()
        .keeping()?
    {
        AnswerOrWait::Answer(numeric) => numeric,
        AnswerOrWait::Waits(_) => None,
    };
    Ok(match numeric {
        Some(luminus_rules::Numeric::Natural) => Some(Candidate {
            text: format!("truncated_difference({b_text}, {a_text})"),
            value: measured(
                &mut check.asking(),
                node,
                Role::TruncatedDifference,
                &[b, a],
            )?,
        }),
        Some(luminus_rules::Numeric::Fixed {
            signed: Some(false),
            ..
        }) => {
            let Some(width) = type_argument(&mut check.asking(), type_, 1)? else {
                return Ok(None);
            };
            let a = measured(&mut check.asking(), node, Role::NaturalOf, &[width, a])?;
            let b = measured(&mut check.asking(), node, Role::NaturalOf, &[width, b])?;
            Some(Candidate {
                text: format!("truncated_difference(natural({b_text}), natural({a_text}))"),
                value: measured(
                    &mut check.asking(),
                    node,
                    Role::TruncatedDifference,
                    &[b, a],
                )?,
            })
        }
        _ => None,
    })
}

/// The value of an operand of a test where the fuel's type stands, at
/// `type_` where it is known, and its type: none where it reads what the
/// head does not hold, a local of the body, which the attempt it is
/// walked under gives up.
// tidy(decides stop_refusal): an operand of a test as a candidate of a measure: the bound is handed
// on first, and any other refusal is no candidate
fn operand(
    check: &mut Walking<'_>,
    node: luminus_abstract_syntax::Node,
    type_: Option<Value>,
) -> Stopping<Option<(Value, Value)>> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        // The operand is read for its value, which the measure writes:
        // its walk stands in no term.
        let read = luminus_rules::Typing::aside(check, |check| {
            let typed = match type_ {
                Some(type_) => {
                    let written = check.checker.rules.writing().written_typed(type_)?;
                    let expected = check.typing().as_expected(&written)?;
                    crate::walk::entries::check_against(check, node, expected)
                }
                None => crate::walk::entries::infer(check, node),
            }?;
            let value = check.typing().value(&typed)?;
            Ok::<_, luminus_checker_state::checker::Stop>((value, typed.type_()))
        });
        use luminus_checker_state::waited::{Ended, Waited};
        Ok(match read.passing_wait_up()? {
            Ok(read) => Tried::Kept(read),
            // An operand that reads what the head does not hold is no
            // candidate; one that waits waits.
            Err(Ended::Refusal(refused)) if refused.is_bound() => return Err(refused.into()),
            Err(Ended::Reported | Ended::Refusal(_)) => Tried::GivenUp(()),
        })
    })?;
    Ok(match tried {
        Tried::Kept(read) => Some(read),
        Tried::GivenUp(()) => None,
    })
}

/// The measure a binder gives, where its type gives one: `natural(x)`
/// at an unsigned type, `x` at the `Natural`, `length(x)` at a `List`.
fn candidate(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    node: luminus_abstract_syntax::Node,
    name: Option<&str>,
    of: luminus_rules::Local,
) -> Stopping<Option<Candidate>> {
    let local = Value::from(of);
    let name = name.unwrap_or("_");
    let type_ = check.checker.rules.local_type(of);
    let type_ = check.checker.rules.converting().weak_head(type_)?;
    let Some(numeric) = check
        .checker
        .rules
        .converting()
        .numeric(type_)
        .refused_as_none()?
    else {
        return Ok(None);
    };
    Ok(match numeric {
        luminus_rules::Numeric::Natural => Some(Candidate {
            text: name.to_string(),
            value: local,
        }),
        luminus_rules::Numeric::Fixed {
            signed: Some(false),
            ..
        } => {
            let Some(width) = type_argument(&mut check.asking(), type_, 1)? else {
                return Ok(None);
            };
            Some(Candidate {
                text: format!("natural({name})"),
                value: measured(&mut check.asking(), node, Role::NaturalOf, &[width, local])?,
            })
        }
        luminus_rules::Numeric::Integer
        | luminus_rules::Numeric::Fixed { .. }
        | luminus_rules::Numeric::Part
        | luminus_rules::Numeric::Rational
        | luminus_rules::Numeric::Float { .. }
        | luminus_rules::Numeric::Other => {
            let is_list = match luminus_checker_asking::shapes::called(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                type_,
            )? {
                Some((mentioned, Some(_))) => luminus_checker_state::roles::plays(
                    check.checker,
                    mentioned.block,
                    mentioned.member,
                    Role::List,
                ),
                _ => false,
            };
            if is_list {
                let Some(item) = type_argument(&mut check.asking(), type_, 0)? else {
                    return Ok(None);
                };
                return Ok(Some(Candidate {
                    text: format!("length({name})"),
                    value: measured(&mut check.asking(), node, Role::Length, &[item, local])?,
                }));
            }
            // Of another inductive type, the number of its constructors.
            // `nodes` is offered: where the run plays none, it is no
            // candidate.
            if !check.checker.rules.converting().counts_nodes(type_)?
                || check.checker.members.offered(Role::Nodes).is_none()
            {
                return Ok(None);
            }
            Some(Candidate {
                text: format!("nodes({name})"),
                value: measured(&mut check.asking(), node, Role::Nodes, &[type_, local])?,
            })
        }
    })
}

/// What a measure of termination reads (LUS1004 at the loop or the
/// function where the run plays one not).
const MEASURE: &str = "a measure of termination";

/// A role a measure of termination reads, applied.
fn measured(
    check: &mut Asking<'_, '_>,
    node: luminus_abstract_syntax::Node,
    role: Role,
    arguments: &[Value],
) -> Stopping<Value> {
    let played = check.checker.needed(role, at_node(node), MEASURE)?;
    luminus_checker_asking::library::applied(check, played, arguments)
}
