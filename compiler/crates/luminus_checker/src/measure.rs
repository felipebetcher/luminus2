//! The measure the checker finds where a part calls itself and no list
//! of its binders goes down at every call (`language/values.md`, How it
//! ends): a `loop` or a function written in a body, whose join point is
//! a part of one, or the definitions of the block of a cycle, alone or
//! several.
//!
//! **One walk.** Each definition of the part has one more binder, last,
//! `fuel`, of the type `Accessible(T, less, m)` with three unknowns
//! (below), `m` the measure, of the scope of its other binders. Whether
//! its calls go down by a list is known only once its body is walked, and
//! walking a body again with a fuel would bind and count each part twice
//! (`steps.rs` says why no walk is done again). So a call of a definition
//! of the part leaves the fuel out and passes an unknown, kept with where
//! the call stands (`Call`). A comparison of two calls may solve one's to
//! the other's: the measure then solves through it, and two calls at one
//! goal pass one value, since two decided terms of one goal are one
//! (`solve_call`).
//!
//! **A definition of the block.** Its body is walked once with no fuel,
//! as a structural definition is, and kept so where its lists go down.
//! Where they do not (`luminus_checker_state`, `termination.rs`, `close_part`), the part is walked
//! again from its source, in a statement made for it (`again_part`): each
//! definition `f` gets a definition with a fuel, its function walked under
//! the fuel, a name of the part standing for its definition with a fuel
//! there (`luminus_checker_state`, `roles.rs`, `own`); then each `f` is its function calling
//! its definition with a fuel at the fuel of its measure. The first body
//! was never read, since a definition unfolds only once its cycle is
//! whole (`Check::stand_at`), and the new one replaces it
//! (`TermBuilder::rewrite_body`). The scopes of a statement end with it,
//! so the walk of the source is the one that has the hypotheses of each
//! call. What the second walk says but the measure's verdict the first
//! said; any other error of it is a fault of the compiler. A part whose
//! declared types name its definitions, or whose instance binder grows
//! (LUS6004), is not walked again.
//!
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
//! reads on a value written with a constructor (`luminus_rules`,
//! `reading.rs`).
//!
//! **The fuel's type** is `Accessible(T, less, m)` with the three
//! unknown while the bodies are walked: one measure is `Less` at the
//! `Natural`, and an order the `Lexicographic` of it at nested pairs, one
//! `T` and one `less` for the whole part. Each is solved to what the entry
//! passes, `every_natural_is_accessible` or
//! `natural_first_pairs_are_accessible` over the rest, at the measure
//! (`fitted`).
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
//! Time: where the lists go down, nothing more. Otherwise, for C
//! columns and K calls, at most C · K decisions for the columns, and a
//! decision for each call and each pair of choices it meets for the
//! order; the columns at most `MOST_COLUMNS`. A definition of the block
//! is walked twice. Space: one entry for each call, and the table.

use luminus_checker_state::checker::Reading as _;
use luminus_checker_state::context::PushedFrame;
use luminus_checker_state::layer::CheckerLayer;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::terms::{Member, Read as _, Unknown};
use luminus_rules::{BinderPart, Budget, DefaultPart, DefaultShape, Local, Passed, Typed, Value};

use crate::layer::Walking;
use luminus_checker_search::deciders::Quietly;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::termination::Source;
use luminus_checker_tokens::fuel::{
    Call, Callee, Candidate, Fuel, Made, Measured, library_applied, library_value, measure_of,
    type_argument,
};
use luminus_names::names::{At, Place};
use luminus_names::role_table::Role;

/// Whether the library gives a fuel: a run with no prelude gives none,
/// and its loops go down by a list or are refused.
pub(crate) fn available(check: &mut Walking<'_>) -> bool {
    check.state.role(Role::EveryNaturalIsAccessible).is_some()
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
    node: luminus_reduced::Node,
    binders: &[(Option<&str>, Value)],
    measured: usize,
) -> Stopping<(Typed, Made)> {
    let tests = tests_of(check, node);
    let accessible = role_member(check, Role::Accessible)?;
    let subject = check.subject();
    let function = luminus_checker_state::resolve::member(check, accessible.0, accessible.1)?;
    let type_ = luminus_checker_tokens::checked::called(
        check,
        function,
        &subject,
        3,
        |check, parameter| {
            Ok::<_, luminus_checker_state::checker::Stop>(
                check.hole_of(parameter.expected.type_())?.1,
            )
        },
    )?;
    let fuel_type = check.value(&type_)?;
    let fuel_type = check.weak_head(fuel_type)?;
    let mut parts = [None; 3];
    for (position, part) in parts.iter_mut().enumerate() {
        let value =
            type_argument(check, fuel_type, position)?.ok_or(luminus_rules::Wrong::malformed())?;
        *part = check.unknown_held(value)?;
    }
    let [Some(of), Some(less), Some(measure)] = parts else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let mut candidates = Vec::new();
    for (below, above) in tests {
        if let Some(candidate) = gap(check, below, above)? {
            candidates.push(candidate);
        }
    }
    for &(name, local) in binders.iter().take(measured) {
        if let Some(candidate) = candidate(check, name, local)? {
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
pub(crate) fn fueled_type<'s>(
    check: &mut Walking<'s>,
    node: luminus_reduced::Node,
    type_: Value,
    names: &[Option<&'s str>],
) -> Stopping<(Typed, Made, usize)> {
    let telescope = check.telescope(type_)?;
    let count = telescope.count() as usize;
    let kind = check.telescope_kind(&telescope).refused_as_none()?;
    let depth = check.state.scope().len();
    let telescope = std::cell::RefCell::new(telescope);
    let mut made = None;
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        count + 1,
        kind,
        (None, None),
        |check, position, _| {
            if position == count {
                let binders: Vec<(Option<&str>, Value)> = check.state.scope()[depth..]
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
            let shape = check.binder_shape(&at)?;
            let parameter = check.parameter(&at)?;
            drop(at);
            let name = shape.name.map(|name| check.rules.name(&name));
            Ok::<_, luminus_checker_state::checker::Stop>(BinderPart {
                name,
                mark: shape.mark,
                constant: shape.constant,
                type_: check.written_typed(parameter)?,
            })
        },
        |check, position, _, asked| {
            // The fuel is found, as `= _` is: no entry by position
            // reaches it, and a call leaves it out (`at_call`).
            if position == count {
                return Ok(DefaultPart::Found);
            }
            let shape = check.binder_shape(&telescope.borrow())?;
            Ok(match shape.default {
                DefaultShape::Written => DefaultPart::Written,
                DefaultShape::Found => DefaultPart::Found,
                DefaultShape::Given(default) => {
                    let typed = check.written_typed(default)?;
                    DefaultPart::Given(luminus_checker_tokens::checked::checked(
                        check, node, typed, asked,
                    )?)
                }
            })
        },
        |check, position, local| {
            // A binder stands by its name, so that an operand of a test
            // reads it and not a local of the same name around the
            // function; its type is read off the function's type at it.
            let name = names.get(position).copied().flatten();
            check.state.enter_marked(name, local, None);
            // Read by the rule again, which refuses or waits where it does
            // not fit.
            #[expect(clippy::let_underscore_must_use, reason = "the rule reads it again")]
            let _ = luminus_checker_asking::unify::give_fitted(
                check,
                &mut telescope.borrow_mut(),
                local,
            );
        },
        |check, _| {
            let result = check.result(&telescope.borrow())?;
            Ok(check.written_typed(result)?)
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
fn tests_of(
    check: &mut Walking<'_>,
    node: luminus_reduced::Node,
) -> Vec<(luminus_reduced::Node, luminus_reduced::Node)> {
    use luminus_reduced::{Expression, NodeKind, Postfix, StatementForm};
    let statement = check.state.statement();
    let stands_for = &check
        .statement_walk
        .uses
        .get_or_insert_with(|| luminus_names::blocks::uses(statement))
        .stands_for;
    let taken_apart =
        |value: luminus_reduced::Node| stands_for.get(&value).copied().unwrap_or(value);
    // The name that calls it, and for a function `self` too.
    let (body, name, by_self) = match statement.expression(node) {
        Expression::Loop { name, body, .. } => (body, Some(name), false),
        Expression::Function { name, body, .. } => (body, name, true),
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Operation { .. }
        | Expression::Error => return Vec::new(),
    };
    let name = name.map(|name| statement.text(name));
    // A call is the name followed by its arguments, or `self` followed by
    // them, since every occurrence of `self` or a label is a call
    // (`language/syntax.md`, Termination); `walk.break()` leaves.
    let calls_it = |part: luminus_reduced::Node| {
        let mut work = vec![part];
        while let Some(at) = work.pop() {
            if let Expression::Operand {
                primary,
                mut postfixes,
            } = statement.expression(at)
                && match statement.expression(primary) {
                    Expression::Name(written) => Some(statement.text(written)) == name,
                    Expression::SelfValue => by_self,
                    Expression::Literal { .. }
                    | Expression::Hole
                    | Expression::Sort
                    | Expression::SelfType
                    | Expression::Constructor { .. }
                    | Expression::Marked { .. }
                    | Expression::Operand { .. }
                    | Expression::TupleType { .. }
                    | Expression::Tuple { .. }
                    | Expression::List { .. }
                    | Expression::Array { .. }
                    | Expression::Block { .. }
                    | Expression::Type { .. }
                    | Expression::Function { .. }
                    | Expression::FunctionType { .. }
                    | Expression::Lambda { .. }
                    | Expression::Match { .. }
                    | Expression::Loop { .. }
                    | Expression::Operation { .. }
                    | Expression::Error => false,
                }
                && postfixes
                    .next()
                    .is_some_and(|first| matches!(statement.postfix(first), Postfix::Call(_)))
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
        match statement.kind(at) {
            NodeKind::Function | NodeKind::FunctionType | NodeKind::Lambda | NodeKind::Loop => {
                continue;
            }
            NodeKind::Match => {
                if let Expression::Match {
                    scrutinee,
                    branches,
                } = statement.expression(at)
                    && let Some(test) = less(statement, taken_apart(scrutinee))
                    && branches.clone().any(|branch| !calls_it(branch))
                {
                    found.push((taken_apart(scrutinee), test));
                }
            }
            NodeKind::Block => {
                if let Expression::Block { items, .. } = statement.expression(at) {
                    let items: Vec<luminus_reduced::Node> = items.collect();
                    for (place, &item) in items.iter().enumerate() {
                        if let StatementForm::Binding {
                            value,
                            exits: Some(exits),
                            ..
                        } = statement.statement(item)
                            && let Some(test) = less(statement, taken_apart(value))
                            && (exits.clone().any(|exit| !calls_it(exit))
                                || !items[place + 1..].iter().any(|rest| calls_it(*rest)))
                        {
                            found.push((taken_apart(value), test));
                        }
                    }
                }
            }
            NodeKind::Error
            | NodeKind::Definition
            | NodeKind::Declaration
            | NodeKind::External
            | NodeKind::Binding
            | NodeKind::Write
            | NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Name
            | NodeKind::Literal
            | NodeKind::Hole
            | NodeKind::Sort
            | NodeKind::SelfValue
            | NodeKind::SelfType
            | NodeKind::Constructor
            | NodeKind::Marked
            | NodeKind::Operand
            | NodeKind::Call
            | NodeKind::Field
            | NodeKind::Dereference
            | NodeKind::Pointer
            | NodeKind::Break
            | NodeKind::Index
            | NodeKind::ConstructorStep
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Binder
            | NodeKind::Given
            | NodeKind::Variadic
            | NodeKind::Tuple
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Branch
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison
            | NodeKind::Alternatives
            | NodeKind::As => {}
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
    statement: luminus_reduced::Statement<'_>,
    node: luminus_reduced::Node,
) -> Option<(luminus_reduced::Node, luminus_reduced::Node)> {
    let luminus_reduced::Expression::Operation {
        level: luminus_reduced::Level::Comparison,
        operands,
    } = statement.expression(node)
    else {
        return None;
    };
    let operands: Vec<_> = operands.collect();
    match operands[..] {
        [(None, a), (Some(luminus_reduced::Operator::Less), b)] => Some((a, b)),
        [(None, b), (Some(luminus_reduced::Operator::Greater), a)] => Some((a, b)),
        _ => None,
    }
}

/// What `b` is above `a` at the head, for a test `a < b`: the truncated
/// difference of the two, of their numbers at an unsigned type. None
/// where an operand does not walk where the fuel's type stands or the
/// two are of no number it reads.
fn gap(
    check: &mut Walking<'_>,
    below: luminus_reduced::Node,
    above: luminus_reduced::Node,
) -> Stopping<Option<Candidate>> {
    let statement = check.state.statement();
    let text =
        |node: luminus_reduced::Node| luminus_checker_report::written::spaced(statement, node);
    let (a_text, b_text) = (text(below), text(above));
    // The type of the test is what an operand that is a name reads, which
    // for a local with a cell is its content; else of the first that
    // walks. The other operand is walked at it.
    let is_name = |node| {
        matches!(
            statement.expression(node),
            luminus_reduced::Expression::Name(_)
        )
    };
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
    let type_ = check.weak_head(type_)?;
    Ok(match check.numeric(type_).refused_as_none()? {
        Some(luminus_rules::Numeric::Natural) => Some(Candidate {
            text: format!("truncated_difference({b_text}, {a_text})"),
            value: library_value(check, Role::TruncatedDifference, &[b, a])?,
        }),
        Some(luminus_rules::Numeric::Fixed {
            signed: Some(false),
            ..
        }) => {
            let Some(width) = type_argument(check, type_, 1)? else {
                return Ok(None);
            };
            let a = library_value(check, Role::NaturalOf, &[width, a])?;
            let b = library_value(check, Role::NaturalOf, &[width, b])?;
            Some(Candidate {
                text: format!("truncated_difference(natural({b_text}), natural({a_text}))"),
                value: library_value(check, Role::TruncatedDifference, &[b, a])?,
            })
        }
        _ => None,
    })
}

/// The value of an operand of a test where the fuel's type stands, at
/// `type_` where it is known, and its type: none where it reads what the
/// head does not hold, a local of the body, which the attempt it is
/// walked under gives up.
fn operand(
    check: &mut Walking<'_>,
    node: luminus_reduced::Node,
    type_: Option<Value>,
) -> Stopping<Option<(Value, Value)>> {
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        // The operand is read for its value, which the measure writes:
        // its walk stands in no term.
        let read = luminus_rules::Typing::aside(check, |check| {
            let typed = match type_ {
                Some(type_) => {
                    let written = check.written_typed(type_)?;
                    let expected = check.as_expected(&written)?;
                    crate::expression::check_against(check, node, expected)
                }
                None => crate::expression::infer(check, node),
            }?;
            let value = check.value(&typed)?;
            Ok::<_, luminus_checker_state::checker::Stop>((value, typed.type_()))
        });
        Ok(match read {
            Ok(read) => Tried::Kept(read),
            // An operand that reads what the head does not hold is no
            // candidate; one that waits waits.
            Err(Stop::Waits(on)) => return Err(Stop::Waits(on)),
            Err(Stop::Refusal(refused)) if refused.is_bound() => return Err(refused.into()),
            Err(Stop::Reported | Stop::Refusal(_)) => Tried::GivenUp(()),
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
    check: &mut Walking<'_>,
    name: Option<&str>,
    local: Value,
) -> Stopping<Option<Candidate>> {
    let Some(of) = local.local() else {
        return Ok(None);
    };
    let name = name.unwrap_or("_");
    let type_ = check.local_type(of);
    let type_ = check.weak_head(type_)?;
    let Some(numeric) = check.numeric(type_).refused_as_none()? else {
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
            let Some(width) = type_argument(check, type_, 1)? else {
                return Ok(None);
            };
            Some(Candidate {
                text: format!("natural({name})"),
                value: library_value(check, Role::NaturalOf, &[width, local])?,
            })
        }
        luminus_rules::Numeric::Integer
        | luminus_rules::Numeric::Fixed { .. }
        | luminus_rules::Numeric::Part
        | luminus_rules::Numeric::Rational
        | luminus_rules::Numeric::Float { .. }
        | luminus_rules::Numeric::Other => {
            let is_list = match luminus_checker_asking::shapes::called(
                check,
                luminus_checker_asking::shapes::Stands::AsItStands,
                type_,
            )? {
                Some((mentioned, Some(_))) => mentioned.block.is_some_and(|block| {
                    luminus_checker_state::roles::plays(check, block, mentioned.member, Role::List)
                }),
                _ => false,
            };
            if is_list {
                let Some(item) = type_argument(check, type_, 0)? else {
                    return Ok(None);
                };
                return Ok(Some(Candidate {
                    text: format!("length({name})"),
                    value: library_value(check, Role::Length, &[item, local])?,
                }));
            }
            // Of another inductive type, the number of its constructors.
            if !check.counts_nodes(type_)? || check.state.role(Role::Nodes).is_none() {
                return Ok(None);
            }
            Some(Candidate {
                text: format!("nodes({name})"),
                value: library_value(check, Role::Nodes, &[type_, local])?,
            })
        }
    })
}

/// The member that plays a role, which the run has where it gives a fuel.
fn role_member<'s>(
    check: &mut Walking<'s>,
    name: Role,
) -> Stopping<(&'s std::sync::Arc<luminus_rules::terms::Block>, Member)> {
    let found = check.state.role(name);
    Ok(found.ok_or(luminus_rules::Wrong::malformed())?)
}

/// The body of a join point with a fuel begins: its calls are kept from
/// here on, in its fuel, which outlives the function: `given_up` or
/// `ends` pops it after the body.
pub(crate) fn begins(
    check: &mut Walking<'_>,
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
pub(crate) fn given_up(check: &mut Walking<'_>, fuel: PushedFrame<Fuel>) -> Stopping<()> {
    check.pop_fuel(fuel)?;
    Ok(())
}

/// The call of a join point in work made last is a turn that waits
/// (`waits.rs`) or one that made progress (`servers.rs`), as `turn`
/// says: its measure need not go down.
pub(crate) fn turn_at_last_call(
    check: &mut Walking<'_>,
    join: Local,
    turn: luminus_checker_tokens::fuel::Turn,
) {
    let inside = check.token_frames().iter::<Fuel>().find_map(|(at, fuel)| {
        fuel.members
            .iter()
            .any(|measured| measured.callee == Callee::Join(join))
            .then_some(at)
    });
    let Some(inside) = inside else {
        return;
    };
    check.change_frame::<Fuel, ()>(inside, move |part| {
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
pub(crate) fn binder_entered(check: &mut Walking<'_>, local: Value) {
    if let Some(local) = local.local() {
        check.change_last_frame::<Fuel, ()>(|fuel| {
            let current = fuel.current;
            let before = fuel.members[current].binder.replace(local);
            (
                (),
                Box::new(move |fuel| fuel.members[current].binder = before),
            )
        });
    }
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
    fn word(self) -> &'static str {
        match self {
            Recursion::Loop => "loop",
            Recursion::Function => "function",
            Recursion::Cycle => "cycle",
        }
    }

    /// The section whose rule says it ends.
    fn section(self) -> &'static str {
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
pub(crate) fn ends(
    check: &mut Walking<'_>,
    fuel: PushedFrame<Fuel>,
    calls: &[Box<[Passed]>],
    place: Place,
    what: Recursion,
) -> Stopping<(Vec<u32>, bool)> {
    let fuel = check.pop_fuel(fuel)?;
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
        let (every, every_type) = library_applied(check, Role::EveryNaturalIsAccessible, &[])?;
        let zero = natural(check, 0)?;
        fitted(check, measured, every_type, zero)?;
        for call in &measured.calls {
            solve_call(check, call, Value::Local(binder))?;
        }
        check.fuel_maker(join, every);
        return Ok((order, waits));
    }
    let at = luminus_checker_tokens::stages::Boundary::paths_meet();
    let maker = decide(check, (&fuel, at), place, what)?;
    check.fuel_maker(join, maker);
    Ok((vec![measured.position as u32], waits))
}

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
fn decide(
    check: &mut Walking<'_>,
    (part, at): (&Fuel, luminus_checker_tokens::stages::Boundary),
    place: Place,
    what: Recursion,
) -> Stopping<Value> {
    luminus_checker_tokens::stages::pressed(check, at, |check| decided(check, part, place, what))
}

/// One search of `decide`: the maker of the entry's fuel, or, where no
/// column nor order goes down and a column read an unknown not solved
/// yet, that unknown, which `decide` presses: the measure is searched
/// where its part ends, and nothing holds the search until later.
fn decided(check: &mut Walking<'_>, part: &Fuel, place: Place, what: Recursion) -> Stopping<Value> {
    let (every, every_type) = library_applied(check, Role::EveryNaturalIsAccessible, &[])?;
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
        return Err(check.state.error_found_by(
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
        return Err(check.state.error_found_by(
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
        .any(|call| call.turn == luminus_checker_tokens::fuel::Turn::Owes);
    if owes {
        best.push_str(" a turn does an observable event, but the loop does not carry the `Obligations` of its thread with nothing owed, so it is no server loop: state `Obligations(thread, .Nil)` as an invariant where the thread owes nothing at each call;");
    }
    Err(check.state.error_found_by(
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
pub(crate) enum Down {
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
impl luminus_checker_state::checker::Leaves for Down {}

/// What a column does at a call where it does not go down. Its wait is a
/// column's, weighed as `Down`'s is.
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
    let Some(asked) = check.entry_type(call.fuel) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let measure = measure_of(check, asked)?;
    let passed = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Value(maker),
        &[measure],
    )?
    .0;
    solve_call(check, call, passed)
}

/// At a call, where it stood: `m' < m` decided, and the call's fuel
/// `fuel.below(m', smaller)`; the values the goal fails under otherwise,
/// and none where the search spent its budget.
fn below(check: &mut Walking<'_>, binder: Local, call: &Call) -> Stopping<Result<(), NotBelow>> {
    let Some(asked) = check.entry_type(call.fuel) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let smaller_measure = measure_of(check, asked)?;
    let fuel = Value::Local(binder);
    let fuel_type = check.local_type(binder);
    let Some((fields, _)) = luminus_checker_report::printer::field_signs(check, fuel_type)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(telescope) = fields.telescope else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let below_type = check.parameter(&telescope)?;
    let mut binders = check.telescope(below_type)?;
    luminus_checker_asking::unify::give_fitted(check, &mut binders, smaller_measure)?;
    let goal = check.parameter(&binders)?;
    // The measure is searched where its part ends, and nothing holds the
    // search until later: a column whose decision waits is kept as one
    // not ruled out, and `decide` presses what it waits on.
    let (answer, _, typed) =
        match luminus_checker_search::deciders::hole_quietly(check, goal, call.at, None) {
            Err(Stop::Waits(on)) => return Ok(Err(NotBelow::Waits(on))),
            answer => answer?,
        };
    match answer {
        Quietly::Proved(()) => {}
        Quietly::Refuted(refutation) => {
            return Ok(Err(NotBelow::Fails(refutation.values(check))));
        }
        Quietly::NoAnswer => return Ok(Err(NotBelow::Fails(String::new()))),
        Quietly::Stopped(budget) => return Ok(Err(NotBelow::Stopped(budget))),
    }
    let smaller = check.value(&typed)?;
    let passed = luminus_checker_asking::unify::applied(
        check,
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
fn fitted(
    check: &mut Walking<'_>,
    fuel: &Measured,
    maker_type: Value,
    measure: Value,
) -> Stopping<()> {
    let given = made_at(check, maker_type, measure)?;
    match luminus_checker_asking::unify::fit(check, given, fuel.fuel_type) {
        Ok(()) => crate::steps::drain(check),
        Err(refusal) => Err(refusal.into()),
    }
}

/// The type of what a maker of fuels gives at a measure:
/// `Accessible(T, less, m)`.
fn made_at(check: &mut Walking<'_>, maker_type: Value, measure: Value) -> Stopping<Value> {
    let mut telescope = check.telescope(maker_type)?;
    luminus_checker_asking::unify::give_fitted(check, &mut telescope, measure)?;
    Ok(check.result(&telescope)?)
}

/// What a measure does at a call: goes down, stays the same by
/// computation, or neither.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    Down,
    Stays,
    Other,
}

/// Holds no value of the region: it may leave an attempt given up.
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
        // What a column does at a call is read and taken back.
        let tried = luminus_checker_state::checker::attempt(check, |check| {
            Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp(
                steps_at(check, part, (caller, at), column),
            ))
        })?;
        let step = match tried {
            luminus_checker_state::checker::Tried::GivenUp(step) => step?,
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
    let (_, every_type) = library_applied(check, Role::EveryNaturalIsAccessible, &[])?;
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
    let fuel_type = check.local_type(binder);
    let measure = measure_of(check, fuel_type)?;
    luminus_checker_state::checker::where_entry_stands(
        check,
        (call.fuel, luminus_checker_state::checker::Parts::Apart),
        |check| step_at(check, binder, call, measure),
    )?
}

/// What the measure does at a call, where it stands: it stays where the
/// measure there converts with the measure at the head, and goes down
/// where `m' < m` is decided.
fn step_at(check: &mut Walking<'_>, binder: Local, call: &Call, measure: Value) -> Stopping<Step> {
    let Some(asked) = check.entry_type(call.fuel) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let smaller_measure = measure_of(check, asked)?;
    if check.converts_where_it_stands(smaller_measure, measure)? {
        return Ok(Step::Stays);
    }
    let goal = below_goal(check, binder, smaller_measure)?;
    Ok(
        match luminus_checker_search::deciders::hole_quietly(check, goal, call.at, None) {
            Ok((Quietly::Proved(()), _, _)) => Step::Down,
            // Not decided where what it read is open: another order may.
            Err(Stop::Waits(_)) => Step::Other,
            Ok((Quietly::Refuted(_) | Quietly::Stopped(_) | Quietly::NoAnswer, _, _)) => {
                Step::Other
            }
            Err(stop) => return Err(stop),
        },
    )
}

/// The goal of `fuel.below` at a smaller measure: `less(m', m)`.
fn below_goal(check: &mut Walking<'_>, binder: Local, smaller_measure: Value) -> Stopping<Value> {
    let fuel_type = check.local_type(binder);
    let Some((fields, _)) = luminus_checker_report::printer::field_signs(check, fuel_type)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let Some(telescope) = fields.telescope else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let below_type = check.parameter(&telescope)?;
    let mut binders = check.telescope(below_type)?;
    luminus_checker_asking::unify::give_fitted(check, &mut binders, smaller_measure)?;
    Ok(check.parameter(&binders)?)
}

/// The fuel of an order of columns, nested pairs from the last: the last
/// a `Natural` with `every_natural_is_accessible`, and each before it
/// `natural_first_pairs_are_accessible` over the rest, its `Objective`
/// decided. Each definition's measure is the tuple of its choices, made
/// where its fuel's type is, so that its unknowns may be solved to it.
/// Its maker where every call goes down by it.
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
            |check| nested_fuel(check, (every, every_type), last, before, place),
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
fn nested_fuel(
    check: &mut Walking<'_>,
    (every, every_type): (Value, Value),
    last: Value,
    before: &[Value],
    place: Place,
) -> Stopping<Option<NestedFuel>> {
    let (mut maker, mut maker_type, mut measure) = (every, every_type, last);
    for &value in before.iter().rev() {
        let made = made_at(check, maker_type, measure)?;
        let made = check.weak_head(made)?;
        let (Some(rest_type), Some(rest_less)) = (
            type_argument(check, made, 0)?,
            type_argument(check, made, 1)?,
        ) else {
            return Ok(None);
        };
        let goal = library_value(check, Role::Objective, &[rest_type])?;
        let (answer, hole, typed) =
            luminus_checker_search::deciders::hole_quietly(check, goal, place, None)?;
        match answer {
            Quietly::Proved(()) => {}
            Quietly::Refuted(_) | Quietly::Stopped(_) | Quietly::NoAnswer => {
                check.give_up_entry(hole)?;
                return Ok(None);
            }
        }
        let objective = check.value(&typed)?;
        let (pairs, pairs_type) = library_applied(
            check,
            Role::NaturalFirstPairsAreAccessible,
            &[rest_type, rest_less, maker, objective],
        )?;
        let pairs_telescope = check.telescope(pairs_type)?;
        let measure_type = check.parameter(&pairs_telescope)?;
        measure = luminus_checker_asking::unify::tuple_at(check, measure_type, &[value, measure])?;
        (maker, maker_type) = (pairs, pairs_type);
    }
    Ok(Some((maker, maker_type, measure)))
}

/// A closed `Natural`.
fn natural(check: &mut Walking<'_>, number: u32) -> Stopping<Value> {
    let natural = library_value(check, Role::Natural, &[])?;
    let written = check.written_typed(natural)?;
    let expected = check.as_expected(&written)?;
    let magnitude: &[u32] = if number == 0 { &[] } else { &[number] };
    let typed = check.number(luminus_rules::Fresh::NEW, expected, false, magnitude)?;
    Ok(check.value(&typed)?)
}

/// What a call passes for its fuel is `value`: its unknown is solved to
/// it, or, where a comparison solved that unknown to another call's
/// first, the two are compared, which solves the other's.
fn solve_call(check: &mut Walking<'_>, call: &Call, value: Value) -> Stopping<()> {
    if check.writer().solution(call.fuel).is_none() {
        return solve(check, call.fuel, value);
    }
    luminus_checker_asking::unify::fits_or_waits(check, call.passed, value)?;
    crate::steps::drain(check)
}

fn solve(check: &mut Walking<'_>, unknown: Unknown, value: Value) -> Stopping<()> {
    check
        .solve_to(unknown, value, None)?
        .map_err(luminus_checker_state::checker::escaped)?;
    crate::steps::drain(check)
}

/// The source of a definition whose value, under its mark, is a
/// function written with its binders and its body; none for any other
/// value, which is not walked again.
pub(crate) fn source_of(
    statement: luminus_reduced::Statement<'_>,
    index: u32,
    value: luminus_reduced::Node,
) -> Option<Source> {
    own_function(statement, value)?;
    Some(Source {
        statement: index,
        value,
        walked: false,
    })
}

/// Walks again each part owed it (`walks_again`).
pub(crate) fn again_owed<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_reduced::Statement<'s>],
) {
    while let Some(part) = check.state.take_again() {
        again_part(check, statements, &part);
    }
}

/// What a second walk said since `diagnostics`: the measure's verdict
/// stands, the first walk said the rest of what the source says, and an
/// error the first walk did not give is a fault of the compiler.
fn verdicts_only(check: &mut Walking<'_>, diagnostics: usize) {
    let run = &mut check.below.state;
    let said = run.take_said_since(diagnostics);
    for diagnostic in said {
        let measure = matches!(
            diagnostic.code,
            Code::CannotProveItEnds | Code::BudgetPassed
        );
        if measure {
            run.say(diagnostic);
        } else if diagnostic.code.severity() == luminus_diagnostics::Severity::Error {
            let place = diagnostic.place;
            run.say(diagnostic);
            run.say(luminus_diagnostics::Diagnostic::new(
                Code::CompilerFault,
                place,
                Message::new(
                    "a definition walked again with a fuel is refused where its first walk was not",
                ),
            ));
        }
    }
}

/// A definition of a cycle walked again, as the second walk sees it.
struct Again<'s> {
    member: Member,
    /// The definition with a fuel it is rewritten to.
    fueled: Member,
    source: Source,
    function: luminus_reduced::Node,
    names: Vec<Option<&'s str>>,
    /// The type of the definition with a fuel, and the position of its
    /// fuel.
    typed: Typed,
    position: usize,
}

/// A part whose calls go down by no list, a definition alone or a
/// cycle, walked again from its source
/// (`language/values.md`, How it ends): each definition `f` gets a
/// definition with a fuel, its type with a last binder `fuel:
/// Accessible(T, less, m)`, whose body is `f`'s function walked again,
/// in one statement for the cycle, where a name of the cycle stands for
/// its definition with a fuel (`luminus_checker_state`, `roles.rs`, `own`). Each call leaves
/// the fuel out and is kept where it stands (`at_call`), and once every
/// body is walked the cycle's measure is found, one order for all of it,
/// each definition's measure a value over its binders (`decide`). The
/// definitions with a fuel close as a cycle of their own, which goes
/// down by the fuel, a piece at each call. Then each `f` is its function
/// calling its definition with a fuel at the fuel of its measure, in a
/// statement of its own. The first bodies were never read: they unfold
/// only once the cycle is whole. Time: one walk of each function, the
/// measure's decisions, and a call for each definition.
fn again_part<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_reduced::Statement<'s>],
    members: &[Member],
) {
    let mut sources = Vec::with_capacity(members.len());
    for member in members {
        let Some(source) = check.state.walk_source_again(*member) else {
            return;
        };
        sources.push(source);
    }
    let first = sources[0].statement;
    check.start_statement(statements[first as usize], first);
    let limits = check.state.admissions().limits();
    check.within(limits);
    let run = &mut check.below.state;
    let diagnostics = run.said().len();
    let declared = run.places().len();
    // The reasons of the first walk stand for the first bodies alone.
    run.forget_reasons_of(members);
    let walked = walk_part(check, statements, members, &sources);
    let (outcome, part) = match walked {
        Ok((part, maker)) => (Ok(()), Some((part, maker))),
        Err(stop) => (Err(stop), None),
    };
    check.state.clear_renamed();
    crate::definition::statement_ends(check, outcome, diagnostics, declared);
    verdicts_only(check, diagnostics);
    let Some((part, maker)) = part else {
        for &member in members {
            check.rules.failed(member);
        }
        return;
    };
    for again in &part {
        rewritten(check, statements, again, maker);
    }
}

/// The walk of a cycle again, in the statement of its first definition:
/// each definition with a fuel declared and walked, then the measure.
fn walk_part<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_reduced::Statement<'s>],
    members: &[Member],
    sources: &[Source],
) -> Stopping<(Vec<Again<'s>>, Value)> {
    let first_unknown = luminus_checker_state::checker::unknowns(check).made();
    let mut part = Vec::with_capacity(members.len());
    let mut measured = Vec::with_capacity(members.len());
    for (&member, &source) in members.iter().zip(sources) {
        let statement = in_statement(check, statements, source.statement);
        let function =
            own_function(statement, source.value).ok_or(luminus_rules::Wrong::malformed())?;
        let names = binder_names(statement, function);
        let type_ = declared_type(check, member)?;
        let (typed, made, position) = fueled_type(check, function, type_, &names)?;
        let fueled = crate::definition::reserve(check, At::Node(function));
        check.rules.declare(fueled, &typed)?;
        let value = check.value(&typed)?;
        crate::definition::decide_by_type(check, fueled, value);
        check.state.renamed(member, fueled);
        measured.push(Measured::of(Callee::Member(fueled), position, made));
        part.push(Again {
            member,
            fueled,
            source,
            function,
            names,
            typed,
            position,
        });
    }
    let fuel = Fuel {
        members: measured,
        current: 0,
    };
    let (fuel, walked) = luminus_checker_tokens::layer::framed(check, fuel, |check| {
        for (at, again) in part.iter().enumerate() {
            check
                .change_last_frame::<Fuel, ()>(|fuel| {
                    let before = std::mem::replace(&mut fuel.current, at);
                    ((), Box::new(move |fuel| fuel.current = before))
                })
                .ok_or(luminus_rules::Wrong::malformed())?;
            let function = walk_fueled(check, statements, again)?;
            let defined = check.rules.body_at_declared(again.fueled, function)?;
            check.logs.bodies.push(defined);
        }
        Ok::<_, luminus_checker_state::checker::Stop>(())
    })?;
    walked?;
    // Said at the definition of the part written first in the source, in
    // its own statement.
    let first = part
        .iter()
        .min_by_key(|again| again.source.statement)
        .ok_or(luminus_rules::Wrong::malformed())?;
    let place = Place::new(first.source.statement, At::Node(first.function));
    let what = if part.len() == 1 {
        Recursion::Function
    } else {
        Recursion::Cycle
    };
    let at = luminus_checker_tokens::stages::Boundary::definition_ends();
    let maker = decide(check, (&fuel, at), place, what)?;
    crate::ends::finish(check, first_unknown)?;
    Ok((part, maker))
}

/// Stands the walk in a statement of the block: its syntax, the places
/// it says, and none of what was read off the syntax of the one before,
/// whose nodes are numbered in that statement.
fn in_statement<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_reduced::Statement<'s>],
    index: u32,
) -> luminus_reduced::Statement<'s> {
    let statement = statements[index as usize];
    let run = &mut check.below.state;
    if run.statement_index() != index {
        check.statement_walk.uses = None;
        check.statement_walk.name_places = None;
        check.statement_walk.ends_at.clear();
    }
    run.stand_in_statement(statement, index);
    statement
}

/// The declared type of a definition, as a value.
fn declared_type(check: &mut Walking<'_>, member: Member) -> Stopping<Value> {
    use luminus_rules::terms::Read;
    let type_ = match check.writer().declaration(member) {
        Some(
            luminus_rules::terms::Declaration::Definition { type_, .. }
            | luminus_rules::terms::Declaration::Declared { type_ },
        ) => type_,
        _ => return Err(luminus_rules::Wrong::malformed().into()),
    };
    Ok(check.evaluate(type_, luminus_rules::Environment::EMPTY)?)
}

/// The names of the binders a function writes.
fn binder_names<'s>(
    statement: luminus_reduced::Statement<'s>,
    function: luminus_reduced::Node,
) -> Vec<Option<&'s str>> {
    match statement.expression(function) {
        luminus_reduced::Expression::Function { binders, .. } => binders
            .map(|binder| match statement.binder(binder) {
                luminus_reduced::BinderForm::Binder { name, .. } => Some(statement.text(name)),
                luminus_reduced::BinderForm::Given { .. }
                | luminus_reduced::BinderForm::Variadic
                | luminus_reduced::BinderForm::Error => None,
            })
            .collect(),
        luminus_reduced::Expression::Lambda { parameters, .. } => parameters
            .map(|parameter| {
                statement
                    .pattern(parameter)
                    .bare()
                    .map(|name| statement.text(name))
            })
            .collect(),
        luminus_reduced::Expression::Name(_)
        | luminus_reduced::Expression::Literal { .. }
        | luminus_reduced::Expression::Hole
        | luminus_reduced::Expression::Sort
        | luminus_reduced::Expression::SelfValue
        | luminus_reduced::Expression::SelfType
        | luminus_reduced::Expression::Constructor { .. }
        | luminus_reduced::Expression::Marked { .. }
        | luminus_reduced::Expression::Operand { .. }
        | luminus_reduced::Expression::TupleType { .. }
        | luminus_reduced::Expression::Tuple { .. }
        | luminus_reduced::Expression::List { .. }
        | luminus_reduced::Expression::Array { .. }
        | luminus_reduced::Expression::Block { .. }
        | luminus_reduced::Expression::Type { .. }
        | luminus_reduced::Expression::FunctionType { .. }
        | luminus_reduced::Expression::Match { .. }
        | luminus_reduced::Expression::Loop { .. }
        | luminus_reduced::Expression::Operation { .. }
        | luminus_reduced::Expression::Error => Vec::new(),
    }
}

/// The body of a definition with a fuel: the function of its
/// definition, walked under its binders and the fuel, as the member in
/// work.
fn walk_fueled<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_reduced::Statement<'s>],
    again: &Again<'s>,
) -> Stopping<Typed> {
    let statement = in_statement(check, statements, again.source.statement);
    let body = function_body(statement, again.function).ok_or(luminus_rules::Wrong::malformed())?;
    let label = match statement.expression(again.function) {
        luminus_reduced::Expression::Function { name, .. } => name,
        luminus_reduced::Expression::Name(_)
        | luminus_reduced::Expression::Literal { .. }
        | luminus_reduced::Expression::Hole
        | luminus_reduced::Expression::Sort
        | luminus_reduced::Expression::SelfValue
        | luminus_reduced::Expression::SelfType
        | luminus_reduced::Expression::Constructor { .. }
        | luminus_reduced::Expression::Marked { .. }
        | luminus_reduced::Expression::Operand { .. }
        | luminus_reduced::Expression::TupleType { .. }
        | luminus_reduced::Expression::Tuple { .. }
        | luminus_reduced::Expression::List { .. }
        | luminus_reduced::Expression::Array { .. }
        | luminus_reduced::Expression::Block { .. }
        | luminus_reduced::Expression::Type { .. }
        | luminus_reduced::Expression::FunctionType { .. }
        | luminus_reduced::Expression::Lambda { .. }
        | luminus_reduced::Expression::Match { .. }
        | luminus_reduced::Expression::Loop { .. }
        | luminus_reduced::Expression::Operation { .. }
        | luminus_reduced::Expression::Error => None,
    };
    let label = label.map(|label| (statement.text(label), again.member));
    let names = &again.names;
    let count = again.position + 1;
    let walk = |check: &mut Walking<'s>| {
        luminus_rules::Typing::member_inside(check, again.fueled, |check, awaited, _| {
            let expected = check
                .as_expected(&again.typed)
                .map_err(luminus_checker_state::checker::Stop::from)?;
            luminus_rules::Typing::definition_walk(check, |check| {
                luminus_checker_asking::function_drivers::function_driven(
                    check,
                    (expected, Some(awaited)),
                    None,
                    count,
                    |check, position| {
                        names
                            .get(position)
                            .copied()
                            .flatten()
                            .map(|name| check.rules.name(name))
                    },
                    |check, position, local, mark| match names.get(position) {
                        Some(name) => check.state.enter(*name, local),
                        None => {
                            binder_entered(check, local);
                            check.state.enter_marked(None, local, mark);
                        }
                    },
                    |check, _, asked| {
                        crate::loops::function_body(check, |check| {
                            luminus_checker_tokens::in_front::body(check, (asked, None), |check| {
                                crate::loops::body(check, body, asked)
                            })
                        })
                    },
                )
            })
        })
    };
    let names = (
        luminus_checker_state::checker::SelfValue(Some(again.member)),
        crate::layer::SelfLabel(label),
    );
    luminus_checker_state::setting::with(check, names, walk)
}

/// A definition of a cycle walked again, rewritten in a statement of its
/// own: its function calling its definition with a fuel, with its
/// binders and the fuel of its measure, which `maker` makes.
fn rewritten<'s>(
    check: &mut Walking<'s>,
    statements: &[luminus_reduced::Statement<'s>],
    again: &Again<'s>,
    maker: Value,
) {
    let index = again.source.statement;
    check.start_statement(statements[index as usize], index);
    let limits = check.state.admissions().limits();
    check.within(limits);
    let run = &mut check.below.state;
    let diagnostics = run.said().len();
    let declared = run.places().len();
    check.statement_walk.defining = Some(again.member);
    let first_unknown = luminus_checker_state::checker::unknowns(check).made();
    let names = &again.names;
    let count = again.position;
    let node = again.function;
    let fueled = again.fueled;
    let body = luminus_rules::Typing::definition_body(check, again.member, |check, awaited, _| {
        crate::definition::body_driven(check, again.member, |check, expected| {
            let depth = check.state.scope().len();
            luminus_checker_asking::function_drivers::function_driven(
                check,
                (expected, Some(awaited)),
                None,
                count,
                |check, position| {
                    names
                        .get(position)
                        .copied()
                        .flatten()
                        .map(|name| check.rules.name(name))
                },
                |check, position, local, mark| {
                    let name = names.get(position).copied().flatten();
                    check.state.enter_marked(name, local, mark);
                },
                |check, _, asked| {
                    crate::loops::function_body(check, |check| {
                        luminus_checker_tokens::in_front::body(check, (asked, None), |check| {
                            let locals: Vec<Value> = check.state.scope()[depth..]
                                .iter()
                                .map(|entry| entry.local)
                                .collect();
                            let callee = check.mention(
                                luminus_rules::Fresh::NEW,
                                luminus_rules::terms::Target::Own(fueled),
                            )?;
                            let subject = check.subject();
                            let called = luminus_checker_tokens::checked::called(
                                check,
                                callee,
                                &subject,
                                count + 1,
                                |check, parameter| {
                                    if parameter.position < count {
                                        let Some(local) = locals[parameter.position].local() else {
                                            return Err(luminus_rules::Wrong::malformed().into());
                                        };
                                        let typed =
                                            check.variable(luminus_rules::Fresh::NEW, local)?;
                                        return luminus_checker_tokens::checked::checked(
                                            check,
                                            node,
                                            typed,
                                            parameter.expected,
                                        );
                                    }
                                    let measure = measure_of(check, parameter.expected.type_())?;
                                    let value = luminus_checker_asking::unify::applied(
                                        check,
                                        luminus_rules::Callee::Value(maker),
                                        &[measure],
                                    )?
                                    .0;
                                    let typed = check.written_typed(value)?;
                                    luminus_checker_tokens::checked::checked(
                                        check,
                                        node,
                                        typed,
                                        parameter.expected,
                                    )
                                },
                            )?;
                            luminus_checker_tokens::checked::checked(check, node, called, asked)
                        })
                    })
                },
            )
        })
        .and_then(|body| crate::ends::finish(check, first_unknown).map(|()| body))
    });
    // The rules write the new body where the statement ends.
    let outcome = body.map(|body| check.logs.bodies.push(body));
    let walked = crate::definition::statement_ends(check, outcome, diagnostics, declared);
    verdicts_only(check, diagnostics);
    if !walked {
        check.rules.failed(again.member);
    }
}

/// The function a value is, under its mark, where it is one written
/// with its body: a function with its binders, or a lambda whose
/// parameters are names.
fn own_function(
    statement: luminus_reduced::Statement<'_>,
    value: luminus_reduced::Node,
) -> Option<luminus_reduced::Node> {
    let form = match luminus_names::marks::marking(statement, value) {
        luminus_names::marks::Marking::Kind(_, operand) => operand,
        luminus_names::marks::Marking::Plain
        | luminus_names::marks::Marking::Sort(..)
        | luminus_names::marks::Marking::Type(..)
        | luminus_names::marks::Marking::Constant(_)
        | luminus_names::marks::Marking::Holding { .. } => value,
    };
    let walked = match statement.expression(form) {
        luminus_reduced::Expression::Function { .. } => true,
        luminus_reduced::Expression::Lambda { mut parameters, .. } => {
            parameters.all(|parameter| statement.pattern(parameter).bare().is_some())
        }
        luminus_reduced::Expression::Name(_)
        | luminus_reduced::Expression::Literal { .. }
        | luminus_reduced::Expression::Hole
        | luminus_reduced::Expression::Sort
        | luminus_reduced::Expression::SelfValue
        | luminus_reduced::Expression::SelfType
        | luminus_reduced::Expression::Constructor { .. }
        | luminus_reduced::Expression::Marked { .. }
        | luminus_reduced::Expression::Operand { .. }
        | luminus_reduced::Expression::TupleType { .. }
        | luminus_reduced::Expression::Tuple { .. }
        | luminus_reduced::Expression::List { .. }
        | luminus_reduced::Expression::Array { .. }
        | luminus_reduced::Expression::Block { .. }
        | luminus_reduced::Expression::Type { .. }
        | luminus_reduced::Expression::FunctionType { .. }
        | luminus_reduced::Expression::Match { .. }
        | luminus_reduced::Expression::Loop { .. }
        | luminus_reduced::Expression::Operation { .. }
        | luminus_reduced::Expression::Error => false,
    };
    walked.then_some(form)
}

/// The body of the function a definition is (`own_function`).
fn function_body(
    statement: luminus_reduced::Statement<'_>,
    function: luminus_reduced::Node,
) -> Option<luminus_reduced::Node> {
    match statement.expression(function) {
        luminus_reduced::Expression::Function { body, .. } => Some(body),
        luminus_reduced::Expression::Lambda { body, .. } => Some(body),
        luminus_reduced::Expression::Name(_)
        | luminus_reduced::Expression::Literal { .. }
        | luminus_reduced::Expression::Hole
        | luminus_reduced::Expression::Sort
        | luminus_reduced::Expression::SelfValue
        | luminus_reduced::Expression::SelfType
        | luminus_reduced::Expression::Constructor { .. }
        | luminus_reduced::Expression::Marked { .. }
        | luminus_reduced::Expression::Operand { .. }
        | luminus_reduced::Expression::TupleType { .. }
        | luminus_reduced::Expression::Tuple { .. }
        | luminus_reduced::Expression::List { .. }
        | luminus_reduced::Expression::Array { .. }
        | luminus_reduced::Expression::Block { .. }
        | luminus_reduced::Expression::Type { .. }
        | luminus_reduced::Expression::FunctionType { .. }
        | luminus_reduced::Expression::Match { .. }
        | luminus_reduced::Expression::Loop { .. }
        | luminus_reduced::Expression::Operation { .. }
        | luminus_reduced::Expression::Error => None,
    }
}
