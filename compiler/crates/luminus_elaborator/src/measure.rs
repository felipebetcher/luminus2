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
//! (`walk.rs` says why no walk is done again). So a call of a definition
//! of the part leaves the fuel out and passes an unknown, kept with where
//! the call stands (`Call`). A comparison of two calls may solve one's to
//! the other's: the measure then solves through it, and two calls at one
//! goal pass one value, since two decided terms of one goal are one
//! (`solve_call`).
//!
//! **A definition of the block.** Its body is walked once with no fuel,
//! as a structural definition is, and kept so where its lists go down.
//! Where they do not (`termination.rs`, `close_part`), the part is walked
//! again from its source, in a statement made for it (`again_part`): each
//! definition `f` gets a definition with a fuel, its function walked under
//! the fuel, a name of the part standing for its definition with a fuel
//! there (`expression.rs`, `own`); then each `f` is its function calling
//! its definition with a fuel at the fuel of its measure. The first body
//! was never read, since a definition unfolds only once its cycle is
//! whole (`Check::stand_at`), and the new one replaces it
//! (`TermBuilder::rewrite_body`). The scopes of a statement end with it,
//! so the walk of the source is the one that has the hypotheses of each
//! call. What the second walk says but the measure's verdict the first
//! said; any other error of it is a fault of the compiler. A part whose
//! declared types name its definitions, or whose instance binder grows
//! (LUS6004), is not walked again. A local function with a key is such a
//! definition too (`local.rs`): its first binders stand for the locals it
//! closes over, and are walked again under their names, which `self`
//! passes again. A part owed a second walk is not closed until it ends,
//! so a definition that mentions it closes after it (`termination.rs`,
//! `close`).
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
//! well-founded recursion of Lean (`Lean.Elab.WF`): the body over a fuel,
//! the decreasing proof at each call, the function called once with the
//! fuel of its measure.
//!
//! **The candidates** are read in the scope of each definition's type, in
//! the order of `values.md`: for each test `a < b` that a `match` or a
//! binding with `else` takes apart, with a side that does not call it (a
//! side that leaves by `name.break()` does not),
//! `truncated_difference(b, a)`, of their numbers at an unsigned type,
//! where both operands walk where the fuel's type stands (a literal, a
//! binder of the head, a value over them; one that reads a local of the
//! body gives no candidate); then for each written variable or binder of
//! an unsigned type, `natural(x)`; of the `Natural`, `x`; of a `List`,
//! `length(x)`; of another inductive type, `nodes(x)`, which the reading
//! reads on a value written with a constructor (`luminus_kernel`,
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
//! Time: where the lists go down, nothing more. Otherwise, for C
//! columns and K calls, at most C · K decisions for the columns, and a
//! decision for each call and each pair of choices it meets for the
//! order; the columns at most `MOST_COLUMNS`. A definition of the block
//! is walked twice. Space: one entry for each call, and the table.

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{
    BinderPart, Budget, DefaultPart, DefaultShape, Local, Parameter, Passed, Typed, Value,
};
use luminus_terms::Read as _;
use luminus_terms::{Member, Unknown};

use crate::deciders::Quietly;
use crate::elaboration::{Elab, Elaboration, Elaborator};
use crate::names::{At, Place};
use crate::roles::Role;
use crate::unknowns::Purpose;

/// A measure the checker may take, with how a reader would write it.
pub(crate) struct Candidate {
    text: String,
    /// The measure, in the scope of the join point's type.
    value: Value,
}

/// What a fuel is the fuel of: a join point, or a definition of a cycle
/// walked again (`again_part`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Callee {
    Join(Local),
    Member(Member),
}

/// A call of a definition of the part in a body of the part. It stood
/// where its fuel was made.
struct Call {
    /// What it passes for the fuel, and that unknown as a value where the
    /// call stands.
    fuel: Unknown,
    passed: Value,
    /// The type of the fuel it passes, at its values.
    expected: Value,
    at: At,
    refined: Option<luminus_kernel::Refinement>,
    /// The definition it calls, by its place in the part.
    callee: usize,
}

/// One definition of a part in work, with its fuel.
struct Measured {
    callee: Callee,
    /// The position of the fuel among its binders.
    position: usize,
    /// Its type, `Accessible(T, less, m)` over three unknowns, in the
    /// scope of the definition's type, and `T`, an unknown of that
    /// scope.
    fuel_type: Value,
    scope: Unknown,
    candidates: Vec<Candidate>,
    /// The fuel binder of its function, once its body is walked.
    binder: Option<Local>,
    /// The calls its body makes of the part.
    calls: Vec<Call>,
}

/// A part whose bodies are in work, each definition with a fuel: a join
/// point alone, or the definitions of a cycle walked again, which share
/// one order (`language/values.md`, How it ends). `current` is the one
/// whose body is walked.
pub(crate) struct Fuel {
    members: Vec<Measured>,
    current: usize,
}

/// What the binder of the fuel is made of, in the scope of a join
/// point's type where the binders before it stand.
pub(crate) struct Made {
    /// An unknown of the scope of the fuel's type: `T`.
    scope: Unknown,
    /// The fuel's type, `Accessible(T, less, m)` over three unknowns, in
    /// their scope.
    fuel_type: Value,
    candidates: Vec<Candidate>,
}

/// Whether the library gives a fuel: a run with no prelude gives none,
/// and its loops go down by a list or are refused.
pub(crate) fn available(check: &mut Elaborator<'_>) -> bool {
    check
        .elaboration
        .role(Role::EveryNaturalIsAccessible)
        .is_some()
}

/// The fuel binder of a join point's type: its type,
/// `Accessible(T, less, m)` with the three unknowns, solved when the body
/// is walked (`fitted`), and what the fuel is made of. `binders` are the
/// locals of the binders before it, each with its name, and `measured`
/// how many of them, the first, a measure may be read of. Called where
/// those binders stand; `node` is the loop or the function, where a
/// refusal is said.
pub(crate) fn binder<'s>(
    check: &mut Elaborator<'s>,
    node: luminus_syntax::Node,
    binders: &[(Option<&str>, Value)],
    measured: usize,
) -> Elab<(Typed, Made)> {
    let tests = tests_of(check, node);
    let accessible = role_member(check, Role::Accessible)?;
    let subject = check.subject();
    let function = crate::resolve::member(check, accessible.0, accessible.1)?;
    let type_ = crate::call::called(check, function, &subject, 3, |check, parameter| {
        Ok::<_, crate::elaboration::Stop>(check.hole_of(parameter.expected.type_())?.1)
    })?;
    let fuel_type = check.value(&type_)?;
    let fuel_type = check.weak_head(fuel_type)?;
    let mut parts = [None; 3];
    for (position, part) in parts.iter_mut().enumerate() {
        let value =
            type_argument(check, fuel_type, position)?.ok_or(luminus_kernel::Wrong::Malformed)?;
        *part = check.unknown_held(value)?;
    }
    let [Some(of), Some(less), Some(measure)] = parts else {
        return Err(luminus_kernel::Wrong::Malformed.into());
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
    check: &mut Elaborator<'s>,
    node: luminus_syntax::Node,
    type_: Value,
    names: &[Option<&'s str>],
) -> Elab<(Typed, Made, usize)> {
    let telescope = check.telescope(type_)?;
    let count = telescope.count() as usize;
    let kind = check.telescope_kind(&telescope).ok();
    let depth = check.elaboration.scope.len();
    let telescope = std::cell::RefCell::new(telescope);
    let mut made = None;
    let typed = crate::signatures::function_type_driven(
        check,
        count + 1,
        kind,
        (None, None),
        |check, position, _| {
            if position == count {
                let binders: Vec<(Option<&str>, Value)> = check.elaboration.scope[depth..]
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
            let name = shape.name.map(|name| check.writer_mut().name(&name));
            Ok::<_, crate::elaboration::Stop>(BinderPart {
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
                    DefaultPart::Given(crate::expression::checked(check, node, typed, asked)?)
                }
            })
        },
        |check, position, local| {
            // A binder stands by its name, so that an operand of a test
            // reads it and not a local of the same name around the
            // function; its type is read off the function's type at it.
            let name = names.get(position).copied().flatten();
            check.elaboration.enter_marked(name, local, None);
            let _ = crate::unify::give_fitted(check, &mut telescope.borrow_mut(), local);
        },
        |check, _| {
            let result = check.result(&telescope.borrow())?;
            Ok(check.written_typed(result)?)
        },
    );
    let (typed, _) = typed?;
    let made = made.ok_or(luminus_kernel::Wrong::Malformed)?;
    Ok((typed, made, count))
}

/// The tests `a < b` of the body of a loop or of a function that a
/// `match` or a binding with `else` takes apart, with a side that does
/// not call it, in the order written: the operands of each, `a` and
/// `b`. A `loop`, a function or a lambda inside it has tests of its own.
/// O(the nodes of the body).
fn tests_of(
    check: &Elaborator<'_>,
    node: luminus_syntax::Node,
) -> Vec<(luminus_syntax::Node, luminus_syntax::Node)> {
    use luminus_syntax::{Expression, NodeKind, Postfix, StatementForm};
    let statement = check.elaboration.statement;
    let (body, calls) = match statement.expression(node) {
        Expression::Loop { name, body, .. } => (body, vec![statement.token_text(name)]),
        Expression::Function {
            name,
            body: Some(body),
            ..
        } => {
            let mut calls = vec!["self"];
            calls.extend(name.map(|name| statement.token_text(name)));
            (body, calls)
        }
        _ => return Vec::new(),
    };
    // A call is the name followed by its arguments; `walk.break()` leaves.
    let calls_it = |part: luminus_syntax::Node| {
        let mut work = vec![part];
        while let Some(at) = work.pop() {
            if let Expression::Operand {
                primary,
                mut postfixes,
            } = statement.expression(at)
                && let Expression::Name(name) = statement.expression(primary)
                && calls.contains(&statement.token_text(name))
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
    let mut found = Vec::new();
    let mut work = vec![body];
    while let Some(at) = work.pop() {
        match statement.kind(at) {
            NodeKind::Function | NodeKind::Lambda | NodeKind::Loop => continue,
            NodeKind::Match => {
                if let Expression::Match {
                    scrutinee,
                    branches,
                } = statement.expression(at)
                    && let Some(test) = less(statement, scrutinee)
                    && branches.clone().any(|branch| !calls_it(branch))
                {
                    found.push(test);
                }
            }
            NodeKind::Block => {
                if let Expression::Block { items, .. } = statement.expression(at) {
                    let items: Vec<luminus_syntax::Node> = items.collect();
                    for (place, &item) in items.iter().enumerate() {
                        if let StatementForm::Binding {
                            value,
                            exits: Some(exits),
                            ..
                        } = statement.statement(item)
                            && let Some(test) = less(statement, value)
                            && (exits.clone().any(|exit| !calls_it(exit))
                                || !items[place + 1..].iter().any(|rest| calls_it(*rest)))
                        {
                            found.push(test);
                        }
                    }
                }
            }
            _ => {}
        }
        work.extend(statement.children(at));
    }
    found.sort_by_key(|(below, _)| statement.first_token(*below).index());
    found
}

/// The operands of `a < b`, or of `b > a`, where an expression is one.
fn less(
    statement: luminus_syntax::Statement<'_>,
    node: luminus_syntax::Node,
) -> Option<(luminus_syntax::Node, luminus_syntax::Node)> {
    let luminus_syntax::Expression::Operation {
        level: luminus_syntax::Level::Comparison,
        operands,
    } = statement.expression(node)
    else {
        return None;
    };
    let operands: Vec<_> = operands.collect();
    match operands[..] {
        [(None, a), (Some(luminus_syntax::TokenKind::Less), b)] => Some((a, b)),
        [(None, b), (Some(luminus_syntax::TokenKind::Greater), a)] => Some((a, b)),
        _ => None,
    }
}

/// What `b` is above `a` at the head, for a test `a < b`: the truncated
/// difference of the two, of their numbers at an unsigned type. None
/// where an operand does not walk where the fuel's type stands or the
/// two are of no number it reads.
fn gap(
    check: &mut Elaborator<'_>,
    below: luminus_syntax::Node,
    above: luminus_syntax::Node,
) -> Elab<Option<Candidate>> {
    let statement = check.elaboration.statement;
    let text = |node: luminus_syntax::Node| {
        let tokens: Vec<&str> = statement
            .tokens(node)
            .map(|token| statement.token_text(token))
            .collect();
        tokens.join(" ")
    };
    let (a_text, b_text) = (text(below), text(above));
    // The type of the test is what an operand that is a name reads, which
    // for a local with a cell is its content; else of the first that
    // walks. The other operand is walked at it.
    let is_name = |node| {
        matches!(
            statement.expression(node),
            luminus_syntax::Expression::Name(_)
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
    Ok(match check.numeric(type_) {
        Ok(luminus_kernel::Numeric::Natural) => Some(Candidate {
            text: format!("truncated_difference({b_text}, {a_text})"),
            value: library_value(check, Role::TruncatedDifference, &[b, a])?,
        }),
        Ok(luminus_kernel::Numeric::Fixed {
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
    check: &mut Elaborator<'_>,
    node: luminus_syntax::Node,
    type_: Option<Value>,
) -> Elab<Option<(Value, Value)>> {
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
        // The operand is read for its value, which the measure writes:
        // its walk stands in no term.
        let read = check.aside(|check| {
            let typed = match type_ {
                Some(type_) => {
                    let written = check.written_typed(type_)?;
                    let expected = check.as_expected(&written)?;
                    crate::expression::check_against(check, node, expected)
                }
                None => crate::expression::infer(check, node),
            }?;
            let value = check.value(&typed)?;
            Ok::<_, crate::elaboration::Stop>((value, typed.type_()))
        });
        Ok(match read {
            Ok(read) => Tried::Kept(read),
            Err(_) => Tried::GivenUp(()),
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
    check: &mut Elaborator<'_>,
    name: Option<&str>,
    local: Value,
) -> Elab<Option<Candidate>> {
    let Value::Local(of) = local else {
        return Ok(None);
    };
    let name = name.unwrap_or("_");
    let type_ = check.local_type(of);
    let type_ = check.weak_head(type_)?;
    let numeric = match check.numeric(type_) {
        Ok(numeric) => numeric,
        Err(_) => return Ok(None),
    };
    Ok(match numeric {
        luminus_kernel::Numeric::Natural => Some(Candidate {
            text: name.to_string(),
            value: local,
        }),
        luminus_kernel::Numeric::Fixed {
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
        _ => {
            let is_list =
                match crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)? {
                    Some((mentioned, Some(_))) => mentioned.block.is_some_and(|block| {
                        crate::operators::plays(check, block, mentioned.member, Role::List)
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
            if !check.counts_nodes(type_)? || check.elaboration.role(Role::Nodes).is_none() {
                return Ok(None);
            }
            Some(Candidate {
                text: format!("nodes({name})"),
                value: library_value(check, Role::Nodes, &[type_, local])?,
            })
        }
    })
}

/// An argument of a type that is a former at its arguments.
fn type_argument(check: &mut Elaborator<'_>, type_: Value, position: usize) -> Elab<Option<Value>> {
    let Some((_, Some(arguments))) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(None);
    };
    if position >= arguments.count() {
        return Ok(None);
    }
    Ok(Some(check.argument_at(arguments, position)?))
}

/// The member that plays a role, which the run has where it gives a fuel.
fn role_member<'s>(
    check: &mut Elaborator<'s>,
    name: Role,
) -> Elab<(&'s std::sync::Arc<luminus_terms::Block>, Member)> {
    let found = check.elaboration.role(name);
    Ok(found.ok_or(luminus_kernel::Wrong::Malformed)?)
}

/// A member of the library at values.
fn library_value(check: &mut Elaborator<'_>, name: Role, values: &[Value]) -> Elab<Value> {
    Ok(library_applied(check, name, values)?.0)
}

fn library_applied(
    check: &mut Elaborator<'_>,
    name: Role,
    values: &[Value],
) -> Elab<(Value, Value)> {
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    let Some((block, member)) = run.role(name) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let target = writer.import(block, member);
    Ok(crate::unify::applied(
        check,
        luminus_kernel::Callee::Member(target),
        values,
    )?)
}

impl Measured {
    fn of(callee: Callee, position: usize, made: Made) -> Self {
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

/// The body of a join point with a fuel begins: its calls are kept from
/// here on.
pub(crate) fn begins(check: &mut Elaborator<'_>, join: Local, position: usize, made: Made) {
    let run = &mut check.elaboration;
    run.logs.fueled.push((join, position));
    run.context.push(Fuel {
        members: vec![Measured::of(Callee::Join(join), position, made)],
        current: 0,
    });
}

/// The fuel binder of the function whose body is walked next.
pub(crate) fn binder_entered(check: &mut Elaborator<'_>, local: Value) {
    if let (Some(fuel), Value::Local(local)) = (check.elaboration.context.last_mut::<Fuel>(), local)
    {
        fuel.members[fuel.current].binder = Some(local);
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
pub(crate) fn at_call(
    check: &mut Elaborator<'_>,
    function: Value,
    parameter: &Parameter,
    at: At,
) -> Option<Elab<Typed>> {
    let position = parameter.position;
    if let Value::Local(join) = function
        && check.elaboration.logs.fueled.contains(&(join, position))
    {
        let inside = check
            .elaboration
            .context
            .iter::<Fuel>()
            .find_map(|(at, fuel)| {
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
    let members_in_work = check.elaboration.context.iter::<Fuel>().any(|(_, fuel)| {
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

/// The definition of a cycle in work whose fuel a binder is: its type is
/// `Accessible(T, ...)` with `T` the unknown of that fuel's type.
fn member_callee(
    check: &mut Elaborator<'_>,
    parameter: &Parameter,
) -> Elab<Option<(usize, usize)>> {
    let weak = check.weak_head(parameter.expected.type_())?;
    let Some(of) = type_argument(check, weak, 0)? else {
        return Ok(None);
    };
    let Some(of) = check.unknown_held(of)? else {
        return Ok(None);
    };
    Ok(check
        .elaboration
        .context
        .iter::<Fuel>()
        .find_map(|(at, fuel)| {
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

fn inner_call(
    check: &mut Elaborator<'_>,
    (inside, callee): (usize, usize),
    parameter: &Parameter,
    at: At,
) -> Elab<Typed> {
    let (fuel, typed) =
        crate::expression::unknown_at(check, parameter.expected, at, Purpose::Made)?;
    let passed = check.value(&typed)?;
    let refined = check.refinement();
    let run = &mut check.elaboration;
    let call = Call {
        fuel,
        passed,
        expected: parameter.expected.type_(),
        at,
        refined,
        callee,
    };
    let part = run.context.get_mut::<Fuel>(inside);
    let current = part.current;
    part.members[current].calls.push(call);
    Ok(typed)
}

/// The fuel a call from outside the body passes: the first, at the
/// measure of the values it calls with, of one measure or of the order
/// its body was found to go down by (`fuel_makers`).
fn entry(check: &mut Elaborator<'_>, join: Local, parameter: &Parameter, at: At) -> Elab<Typed> {
    let measure = measure_of(check, parameter.expected.type_())?;
    let maker = check
        .elaboration
        .logs
        .fuel_makers
        .iter()
        .rev()
        .find(|(of, _)| *of == join)
        .map(|(_, maker)| *maker);
    let value = match maker {
        Some(maker) => {
            crate::unify::applied(check, luminus_kernel::Callee::Value(maker), &[measure])?.0
        }
        None => library_value(check, Role::EveryNaturalIsAccessible, &[measure])?,
    };
    let typed = check.written_typed(value)?;
    crate::expression::checked(check, node_of(at)?, typed, parameter.expected)
}

fn node_of(at: At) -> Elab<luminus_syntax::Node> {
    match at {
        At::Node(node) => Ok(node),
        _ => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// The measure a fuel's type reads: `m` of `Accessible(less, m)`.
fn measure_of(check: &mut Elaborator<'_>, type_: Value) -> Elab<Value> {
    let weak = check.weak_head(type_)?;
    type_argument(check, weak, 2)?.ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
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
/// found (`decide`). `calls` is what each call passes, as the rules read
/// it, and `place` where the loop is written.
pub(crate) fn ends(
    check: &mut Elaborator<'_>,
    calls: &[Box<[Passed]>],
    place: Place,
    what: Recursion,
) -> Elab<Vec<u32>> {
    let mut fuel = check.elaboration.context.pop::<Fuel>();
    let Callee::Join(join) = fuel.members[0].callee else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    // A call that waits goes down by its wait, and its next turn may have
    // any measure: it passes the entry's fuel at its values, and no
    // measure is asked to go down at it (`loops.rs`, `waits_at_call`).
    let waited: Vec<luminus_syntax::Node> = check
        .elaboration
        .logs
        .waited
        .iter()
        .filter(|(of, _)| *of == Value::Local(join))
        .map(|&(_, node)| node)
        .collect();
    let (waiting, going): (Vec<Call>, Vec<Call>) = std::mem::take(&mut fuel.members[0].calls)
        .into_iter()
        .partition(|call| matches!(call.at, At::Node(node) if waited.contains(&node)));
    fuel.members[0].calls = going;
    let measured = &fuel.members[0];
    let binder = measured.binder.ok_or(luminus_kernel::Wrong::Malformed)?;
    if let Some(order) = crate::termination::join_order(calls, place) {
        // The list goes down: the fuel is passed as it is.
        let (every, every_type) = library_applied(check, Role::EveryNaturalIsAccessible, &[])?;
        let zero = natural(check, 0)?;
        fitted(check, measured, every_type, zero)?;
        for call in measured.calls.iter().chain(&waiting) {
            solve_call(check, call, Value::Local(binder))?;
        }
        check.elaboration.logs.fuel_makers.push((join, every));
        return Ok(order);
    }
    let maker = decide(check, &fuel, place, what)?;
    for call in &waiting {
        let measure = measure_of(check, call.expected)?;
        let value =
            crate::unify::applied(check, luminus_kernel::Callee::Value(maker), &[measure])?.0;
        solve_call(check, call, value)?;
    }
    check.elaboration.logs.fuel_makers.push((join, maker));
    Ok(vec![fuel.members[0].position as u32])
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
fn decide(check: &mut Elaborator<'_>, part: &Fuel, place: Place, what: Recursion) -> Elab<Value> {
    let (every, every_type) = library_applied(check, Role::EveryNaturalIsAccessible, &[])?;
    let Some(columns) = columns(part) else {
        return Err(check.elaboration.error_found_by(
            Code::BudgetPassed,
            "errors.md#limits",
            place.at,
            crate::elaboration::passed(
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
        use crate::elaboration::Tried;
        let tried = crate::elaboration::attempt(check, |check| {
            let measures = measures(check, part, column)?;
            Ok(match goes_down(check, part, every_type, &measures)? {
                Down::Every => Tried::Kept(()),
                down => Tried::GivenUp(down),
            })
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
        return Err(check.elaboration.error_found_by(
            Code::BudgetPassed,
            "errors.md#limits",
            place.at,
            crate::elaboration::passed(&what, budget),
        ));
    }
    // A column that read an unknown not solved yet is not ruled out
    // either: the measure is searched where its part ends and cannot
    // wait, so it stops with what it waited on (LUS2002).
    if let Some(on) = waited {
        return Err(crate::unify::waits_not_yet(check, on, place.at));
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
    let best = match best {
        Some((_, text, fails)) => format!(" `{text}` does not go down at a call{fails};"),
        None => String::new(),
    };
    Err(check.elaboration.error_found_by(
        Code::CannotProveItEnds,
        what.section(),
        place.at,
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
fn measures(check: &mut Elaborator<'_>, part: &Fuel, column: &[Choice]) -> Elab<Vec<Value>> {
    (0..column.len())
        .map(|at| measures_of(check, part, column, at))
        .collect()
}

/// Whether a measure goes down at every call.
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

/// What a column does at a call where it does not go down.
enum NotBelow {
    /// It fails, under the values shown.
    Fails(String),
    /// The search spent this budget.
    Stopped(Budget),
    /// It reads that unknown, not solved yet.
    Waits(Unknown),
}

/// Each definition's measure is the one given, its fuel's type what
/// `maker_type` gives at it, and each call passes `fuel.below(m',
/// smaller)`, `smaller` decided where the call stands: until one is not.
fn goes_down(
    check: &mut Elaborator<'_>,
    part: &Fuel,
    maker_type: Value,
    measures: &[Value],
) -> Elab<Down> {
    for (measured, measure) in part.members.iter().zip(measures) {
        fitted(check, measured, maker_type, *measure)?;
    }
    let mut decided = 0;
    for measured in &part.members {
        let binder = measured.binder.ok_or(luminus_kernel::Wrong::Malformed)?;
        for call in &measured.calls {
            let there = crate::elaboration::Surroundings {
                standing: crate::elaboration::standing_of(check, call.fuel),
                depth: check.writer().unknown_depth(call.fuel),
                parts: crate::elaboration::Parts::Apart,
            };
            let below = crate::elaboration::elsewhere(check, there, |check| {
                let from = crate::elaboration::stand_under(check, call.refined);
                let below = below(check, binder, call);
                crate::elaboration::stand_under(check, from);
                below
            })?;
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

/// At a call, where it stood: `m' < m` decided, and the call's fuel
/// `fuel.below(m', smaller)`; the values the goal fails under otherwise,
/// and none where the search spent its budget.
fn below(check: &mut Elaborator<'_>, binder: Local, call: &Call) -> Elab<Result<(), NotBelow>> {
    let Some(asked) = check.entry_type(call.fuel) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let smaller_measure = measure_of(check, asked)?;
    let fuel = Value::Local(binder);
    let fuel_type = check.local_type(binder);
    let Some((fields, _)) = crate::expression::field_signs(check, fuel_type)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Some(telescope) = fields.telescope else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let below_type = check.parameter(&telescope)?;
    let mut binders = check.telescope(below_type)?;
    crate::unify::give_fitted(check, &mut binders, smaller_measure)?;
    let goal = check.parameter(&binders)?;
    let (answer, hole, typed) = crate::deciders::hole_quietly(check, goal, call.at)?;
    match answer {
        Quietly::Proved(()) => {}
        Quietly::Refuted(refutation) => {
            return Ok(Err(NotBelow::Fails(refutation.values(check))));
        }
        Quietly::Blocked(on) => {
            check.give_up_entry(hole)?;
            return Ok(Err(NotBelow::Waits(on)));
        }
        Quietly::NoAnswer => return Ok(Err(NotBelow::Fails(String::new()))),
        Quietly::Stopped(budget) => return Ok(Err(NotBelow::Stopped(budget))),
    }
    let smaller = check.value(&typed)?;
    let passed = crate::unify::applied(
        check,
        luminus_kernel::Callee::Field(fuel, 0),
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
/// (`luminus_kernel`, `quote.rs`, `restrict`), which the comparison
/// solves through.
fn fitted(
    check: &mut Elaborator<'_>,
    fuel: &Measured,
    maker_type: Value,
    measure: Value,
) -> Elab<()> {
    let given = made_at(check, maker_type, measure)?;
    match crate::unify::fit(check, given, fuel.fuel_type) {
        Ok(()) => crate::unify::drain(check),
        Err(refusal) => Err(refusal.into()),
    }
}

/// The type of what a maker of fuels gives at a measure:
/// `Accessible(T, less, m)`.
fn made_at(check: &mut Elaborator<'_>, maker_type: Value, measure: Value) -> Elab<Value> {
    let mut telescope = check.telescope(maker_type)?;
    crate::unify::give_fitted(check, &mut telescope, measure)?;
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

/// An order of columns, the first counting most, by which every call
/// goes down: at each call one goes down and each before it stays the
/// same (`language/values.md`, How it ends). What each call does under
/// each pair of choices, its caller's and its callee's, is decided once
/// and kept; then the order is chosen greedily, as Lean's `GuessLex`
/// does (`Lean/Elab/PreDefinition/WF/GuessLex.lean`, after Bulwahn,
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
    check: &mut Elaborator<'_>,
    part: &Fuel,
    columns: &[Vec<Choice>],
    every: (Value, Value),
    place: Place,
) -> Elab<Option<Value>> {
    let calls: Vec<(usize, &Call)> = part
        .members
        .iter()
        .enumerate()
        .flat_map(|(caller, measured)| measured.calls.iter().map(move |call| (caller, call)))
        .collect();
    if columns.len() < 2 || calls.is_empty() {
        return Ok(None);
    }
    let mut table: luminus_structures::Map<(usize, Choice, Choice), Step> =
        luminus_structures::Map::default();
    let mut step_of = |check: &mut Elaborator<'_>, call: usize, column: &[Choice]| -> Elab<Step> {
        let (caller, at) = calls[call];
        let key = (call, column[caller], column[at.callee]);
        if let Some(step) = table.get(&key) {
            return Ok(*step);
        }
        // What a column does at a call is read and taken back.
        let tried = crate::elaboration::attempt(check, |check| {
            Ok(crate::elaboration::Tried::<(), _>::GivenUp(steps_at(
                check,
                part,
                (caller, at),
                column,
            )))
        })?;
        let step = match tried {
            crate::elaboration::Tried::GivenUp(step) => step?,
            crate::elaboration::Tried::Kept(()) => Step::Other,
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
    use crate::elaboration::Tried;
    let tried = crate::elaboration::attempt(check, |check| {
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
    check: &mut Elaborator<'_>,
    part: &Fuel,
    (caller, call): (usize, &Call),
    column: &[Choice],
) -> Elab<Step> {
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
    let binder = measured.binder.ok_or(luminus_kernel::Wrong::Malformed)?;
    let fuel_type = check.local_type(binder);
    let measure = measure_of(check, fuel_type)?;
    let there = crate::elaboration::Surroundings {
        standing: crate::elaboration::standing_of(check, call.fuel),
        depth: check.writer().unknown_depth(call.fuel),
        parts: crate::elaboration::Parts::Apart,
    };
    crate::elaboration::elsewhere(check, there, |check| {
        let from = crate::elaboration::stand_under(check, call.refined);
        let step = step_at(check, binder, call, measure);
        crate::elaboration::stand_under(check, from);
        step
    })
}

/// What the measure does at a call, where it stands: it stays where the
/// measure there converts with the measure at the head, and goes down
/// where `m' < m` is decided.
fn step_at(check: &mut Elaborator<'_>, binder: Local, call: &Call, measure: Value) -> Elab<Step> {
    let Some(asked) = check.entry_type(call.fuel) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let smaller_measure = measure_of(check, asked)?;
    if check.converts_as_it_stands(smaller_measure, measure)? {
        return Ok(Step::Stays);
    }
    let goal = below_goal(check, binder, smaller_measure)?;
    Ok(match crate::deciders::hole_quietly(check, goal, call.at)? {
        (Quietly::Proved(()), _, _) => Step::Down,
        // Not decided where what it read is open: another order may.
        (Quietly::Blocked(_), hole, _) => {
            check.give_up_entry(hole)?;
            Step::Other
        }
        (Quietly::Refuted(_) | Quietly::Stopped(_) | Quietly::NoAnswer, _, _) => Step::Other,
    })
}

/// The goal of `fuel.below` at a smaller measure: `less(m', m)`.
fn below_goal(check: &mut Elaborator<'_>, binder: Local, smaller_measure: Value) -> Elab<Value> {
    let fuel_type = check.local_type(binder);
    let Some((fields, _)) = crate::expression::field_signs(check, fuel_type)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Some(telescope) = fields.telescope else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let below_type = check.parameter(&telescope)?;
    let mut binders = check.telescope(below_type)?;
    crate::unify::give_fitted(check, &mut binders, smaller_measure)?;
    Ok(check.parameter(&binders)?)
}

/// The fuel of an order of columns, nested pairs from the last: the last
/// a `Natural` with `every_natural_is_accessible`, and each before it
/// `natural_first_pairs_are_accessible` over the rest, its `Objective`
/// decided. Each definition's measure is the tuple of its choices, made
/// where its fuel's type is, so that its unknowns may be solved to it.
/// Its maker where every call goes down by it.
fn ordered(
    check: &mut Elaborator<'_>,
    part: &Fuel,
    chosen: &[&Vec<Choice>],
    (every, every_type): (Value, Value),
    place: Place,
) -> Elab<Option<Value>> {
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
        let there = crate::elaboration::Surroundings {
            standing: crate::elaboration::standing_of(check, measured.scope),
            depth: check.writer().unknown_depth(measured.scope),
            parts: crate::elaboration::Parts::Apart,
        };
        let built = crate::elaboration::elsewhere(check, there, |check| {
            nested_fuel(check, (every, every_type), last, before, place)
        })?;
        let Some((made, made_type, measure)) = built else {
            return Ok(None);
        };
        maker.get_or_insert((made, made_type));
        measures.push(measure);
    }
    let Some((maker, maker_type)) = maker else {
        return Ok(None);
    };
    Ok(match goes_down(check, part, maker_type, &measures)? {
        Down::Every => Some(maker),
        Down::Until { .. } | Down::Stopped(_) | Down::Waits(_) => None,
    })
}

/// The measure of one definition of a part in a column.
fn measures_of(
    check: &mut Elaborator<'_>,
    part: &Fuel,
    column: &[Choice],
    at: usize,
) -> Elab<Value> {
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
    check: &mut Elaborator<'_>,
    (every, every_type): (Value, Value),
    last: Value,
    before: &[Value],
    place: Place,
) -> Elab<Option<NestedFuel>> {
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
        let (answer, hole, typed) = crate::deciders::hole_quietly(check, goal, place.at)?;
        match answer {
            Quietly::Proved(()) => {}
            Quietly::Blocked(_) | Quietly::Refuted(_) | Quietly::Stopped(_) | Quietly::NoAnswer => {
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
        measure = crate::unify::tuple_at(check, measure_type, &[value, measure])?;
        (maker, maker_type) = (pairs, pairs_type);
    }
    Ok(Some((maker, maker_type, measure)))
}

/// A closed `Natural`.
fn natural(check: &mut Elaborator<'_>, number: u32) -> Elab<Value> {
    let natural = library_value(check, Role::Natural, &[])?;
    let written = check.written_typed(natural)?;
    let expected = check.as_expected(&written)?;
    let magnitude: &[u32] = if number == 0 { &[] } else { &[number] };
    let typed = check.number(luminus_kernel::Fresh::NEW, expected, false, magnitude)?;
    Ok(check.value(&typed)?)
}

/// What a call passes for its fuel is `value`: its unknown is solved to
/// it, or, where a comparison solved that unknown to another call's
/// first, the two are compared, which solves the other's.
fn solve_call(check: &mut Elaborator<'_>, call: &Call, value: Value) -> Elab<()> {
    if check.writer().solution(call.fuel).is_none() {
        return solve(check, call.fuel, value);
    }
    crate::unify::fits_or_waits(check, call.passed, value)?;
    crate::unify::drain(check)
}

fn solve(check: &mut Elaborator<'_>, unknown: Unknown, value: Value) -> Elab<()> {
    match check.solve_to(unknown, value, None)? {
        Ok(()) => crate::unify::drain(check),
        Err(_) => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// The function a definition is, as its statement wrote it with its
/// body: the statement and the value of the definition.
#[derive(Clone)]
pub(crate) struct Source<'s> {
    pub(crate) statement: u32,
    pub(crate) value: luminus_syntax::Node,
    /// The names of the locals a member a block binds closes over, the
    /// first binders of its declared type (`local.rs`): its function
    /// writes none of them. None for a definition of the top level.
    closed: Vec<&'s str>,
    /// Whether it was walked again already.
    walked: bool,
}

impl<'s> Source<'s> {
    /// The source of a definition whose value, under its mark, is a
    /// function written with its binders and its body; none for any
    /// other value, which is not walked again.
    pub(crate) fn of(
        statement: luminus_syntax::Statement<'_>,
        index: u32,
        value: luminus_syntax::Node,
    ) -> Option<Self> {
        own_function(statement, value)?;
        Some(Self {
            statement: index,
            value,
            closed: Vec::new(),
            walked: false,
        })
    }

    /// The same source, of a member a block binds that closes over the
    /// locals of these names.
    pub(crate) fn closing(self, closed: Vec<&'s str>) -> Self {
        Self { closed, ..self }
    }
}

/// Whether a part whose calls go down by no list is walked again with a
/// fuel: each of its definitions was written by its statement as a
/// function and was not walked again, and the library gives a fuel.
pub(crate) fn walks_again(
    run: &mut Elaboration<'_>,
    writer: &luminus_kernel::Writer<'_>,
    members: &[Member],
) -> bool {
    members.iter().all(|member| {
        run.cycles
            .sources
            .get(member)
            .is_some_and(|source| !source.walked)
            && !type_names_any(writer, *member, members)
    }) && run.role(Role::EveryNaturalIsAccessible).is_some()
}

/// Whether the declared type of a definition names one of `members`,
/// through the solutions of the unknowns it holds: a type is no body,
/// and a name of the cycle there is not walked again, so such a cycle
/// goes down by its lists or not at all. O(the nodes of the type).
fn type_names_any(writer: &luminus_kernel::Writer<'_>, member: Member, members: &[Member]) -> bool {
    use luminus_terms::{Declaration, Form, Read, Target};
    let type_ = match writer.declaration(member) {
        Some(Declaration::Definition { type_, .. } | Declaration::Declared { type_ }) => type_,
        _ => return false,
    };
    let mut work = vec![type_];
    while let Some(term) = work.pop() {
        match writer.form(term) {
            Form::Mention(Target::Own(named), _) if members.contains(&named) => return true,
            Form::Unknown { unknown, .. } => work.extend(writer.solution(unknown)),
            form => form.parts(|branch| writer.branch_form(branch), &mut |part, _| {
                work.push(part)
            }),
        }
    }
    false
}

/// Walks again each part owed it (`walks_again`). Whether every one
/// stands.
pub(crate) fn again_owed<'s>(
    check: &mut Elaborator<'s>,
    statements: &[luminus_syntax::Statement<'s>],
) -> bool {
    let mut whole = true;
    while !check.elaboration.cycles.again.is_empty() {
        let part = check.elaboration.cycles.again.remove(0);
        whole &= again_part(check, statements, &part);
    }
    whole
}

/// What a second walk said since `diagnostics`: the measure's verdict
/// stands, the first walk said the rest of what the source says, and an
/// error the first walk did not give is a fault of the compiler.
fn verdicts_only(check: &mut Elaborator<'_>, diagnostics: usize) {
    let run = &mut check.elaboration;
    let said = run.logs.diagnostics.split_off(diagnostics);
    for diagnostic in said {
        let measure = matches!(
            diagnostic.code,
            Code::CannotProveItEnds | Code::BudgetPassed
        );
        if measure {
            run.logs.diagnostics.push(diagnostic);
        } else if diagnostic.code.severity() == luminus_diagnostics::Severity::Error {
            let place = diagnostic.place;
            run.logs.diagnostics.push(diagnostic);
            run.logs.diagnostics.push(luminus_diagnostics::Diagnostic::new(
                Code::CompilerFault,
                place,
                Message::new("a definition walked again with a fuel is refused where its first walk was not"),
            ));
        }
    }
}

/// A definition of a cycle walked again, as the second walk sees it.
struct Again<'s> {
    member: Member,
    /// The definition with a fuel it is rewritten to.
    fueled: Member,
    source: Source<'s>,
    function: luminus_syntax::Node,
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
/// its definition with a fuel (`expression.rs`, `own`). Each call leaves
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
    check: &mut Elaborator<'s>,
    statements: &[luminus_syntax::Statement<'s>],
    members: &[Member],
) -> bool {
    let mut sources = Vec::with_capacity(members.len());
    for member in members {
        let Some(source) = check.elaboration.cycles.sources.get_mut(member) else {
            return false;
        };
        source.walked = true;
        sources.push(source.clone());
    }
    let first = sources[0].statement;
    crate::elaboration::start(check, statements[first as usize], first);
    let limits = check.elaboration.kernel.limits();
    check.within(limits);
    check.forming(None);
    let run = &mut check.elaboration;
    let diagnostics = run.logs.diagnostics.len();
    let declared = run.places.len();
    run.logs.reasons.retain(|(of, _)| !members.contains(of));
    let walked = walk_part(check, statements, members, &sources);
    let (outcome, part) = match walked {
        Ok((part, maker)) => (Ok(()), Some((part, maker))),
        Err(stop) => (Err(stop), None),
    };
    check.elaboration.cycles.renamed.clear();
    let mut whole = crate::definition::statement_ends(check, outcome, diagnostics, declared);
    verdicts_only(check, diagnostics);
    let Some((part, maker)) = part else {
        for &member in members {
            check.writer_mut().assume(member);
        }
        return false;
    };
    for again in &part {
        whole &= rewritten(check, statements, again, maker);
    }
    whole
}

/// The walk of a cycle again, in the statement of its first definition:
/// each definition with a fuel declared and walked, then the measure.
fn walk_part<'s>(
    check: &mut Elaborator<'s>,
    statements: &[luminus_syntax::Statement<'s>],
    members: &[Member],
    sources: &[Source<'s>],
) -> Elab<(Vec<Again<'s>>, Value)> {
    let first_unknown = crate::elaboration::unknowns(check).len();
    let mut part = Vec::with_capacity(members.len());
    let mut measured = Vec::with_capacity(members.len());
    for (&member, source) in members.iter().zip(sources) {
        let source = source.clone();
        let statement = in_statement(check, statements, source.statement);
        let function =
            own_function(statement, source.value).ok_or(luminus_kernel::Wrong::Malformed)?;
        // The binders that stand for the locals a member a block binds
        // closes over come first, under the names of those locals.
        let names: Vec<Option<&'s str>> = source
            .closed
            .iter()
            .map(|name| Some(*name))
            .chain(binder_names(statement, function))
            .collect();
        let type_ = declared_type(check, member)?;
        let (typed, made, position) = fueled_type(check, function, type_, &names)?;
        let fueled = crate::definition::reserve(check, At::Node(function));
        check.writer_mut().declare(fueled, &typed);
        let value = check.value(&typed)?;
        crate::definition::decide_by_type(check, fueled, value);
        check.elaboration.cycles.renamed.push((member, fueled));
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
    check.elaboration.context.push(Fuel {
        members: measured,
        current: 0,
    });
    let walked = (|| {
        for (at, again) in part.iter().enumerate() {
            check
                .elaboration
                .context
                .last_mut::<Fuel>()
                .ok_or(luminus_kernel::Wrong::Malformed)?
                .current = at;
            let function = walk_fueled(check, statements, again)?;
            check.elaboration.logs.lifted.push((again.fueled, function));
        }
        Ok::<_, crate::elaboration::Stop>(())
    })();
    let fuel = check.elaboration.context.pop::<Fuel>();
    walked?;
    let place = check.elaboration.place(At::Node(part[0].function));
    let what = if part.len() == 1 {
        Recursion::Function
    } else {
        Recursion::Cycle
    };
    let maker = decide(check, &fuel, place, what)?;
    crate::unify::finish(check, first_unknown)?;
    Ok((part, maker))
}

/// Stands the walk in a statement of the block: its syntax, the places
/// it says, and none of what was read off the syntax of the one before,
/// whose nodes are numbered in that statement.
fn in_statement<'s>(
    check: &mut Elaborator<'s>,
    statements: &[luminus_syntax::Statement<'s>],
    index: u32,
) -> luminus_syntax::Statement<'s> {
    let statement = statements[index as usize];
    let run = &mut check.elaboration;
    if run.statement_index != index {
        run.of_statement.uses = None;
        run.of_statement.name_places = None;
        run.of_statement.ends_at = luminus_structures::Map::default();
    }
    run.statement = statement;
    run.statement_index = index;
    statement
}

/// The declared type of a definition, as a value.
fn declared_type(check: &mut Elaborator<'_>, member: Member) -> Elab<Value> {
    use luminus_terms::Read;
    let type_ = match check.writer().declaration(member) {
        Some(
            luminus_terms::Declaration::Definition { type_, .. }
            | luminus_terms::Declaration::Declared { type_ },
        ) => type_,
        _ => return Err(luminus_kernel::Wrong::Malformed.into()),
    };
    Ok(check.evaluate(type_, luminus_kernel::Environment::EMPTY)?)
}

/// The names of the binders a function writes.
fn binder_names<'s>(
    statement: luminus_syntax::Statement<'s>,
    function: luminus_syntax::Node,
) -> Vec<Option<&'s str>> {
    match statement.expression(function) {
        luminus_syntax::Expression::Function { binders, .. } => binders
            .map(|binder| match statement.binder(binder) {
                luminus_syntax::BinderForm::Binder { name, .. } => Some(statement.token_text(name)),
                _ => None,
            })
            .collect(),
        luminus_syntax::Expression::Lambda { parameters, .. } => parameters
            .map(|parameter| match statement.pattern(parameter) {
                luminus_syntax::Pattern::Name(name) => Some(statement.token_text(name)),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The body of a definition with a fuel: the function of its
/// definition, walked under its binders and the fuel, as the member in
/// work.
fn walk_fueled<'s>(
    check: &mut Elaborator<'s>,
    statements: &[luminus_syntax::Statement<'s>],
    again: &Again<'s>,
) -> Elab<Typed> {
    let statement = in_statement(check, statements, again.source.statement);
    let body = function_body(statement, again.function).ok_or(luminus_kernel::Wrong::Malformed)?;
    let label = match statement.expression(again.function) {
        luminus_syntax::Expression::Function { name, .. } => name,
        _ => None,
    };
    let run = &mut check.elaboration;
    run.of_statement.self_value = Some(again.member);
    run.of_statement.self_label = label.map(|label| (statement.token_text(label), again.member));
    // A member a block binds calls itself at the binders that stand for
    // the locals it closes over: each is named by its level here, as in
    // its first walk (`local.rs`, `member_at`).
    let closing = again.source.closed.len();
    let first_closed = run.closed.len();
    if closing > 0 {
        run.of_statement.self_value_closed = Some(
            (first_closed..first_closed + closing)
                .map(|index| crate::signatures::Item::Closed(index as u32, again.function))
                .collect(),
        );
    }
    check.member_begins(again.fueled);
    let awaited = check.function_caller_begins(again.fueled);
    let expected = check.as_expected(&again.typed);
    let names = &again.names;
    let count = again.position + 1;
    let walked = expected.map_err(Into::into).and_then(|expected| {
        check.definition_walked(|check| {
            crate::functions::function_driven(
                check,
                (expected, Some(awaited)),
                None,
                count,
                |check, position| {
                    names
                        .get(position)
                        .copied()
                        .flatten()
                        .map(|name| check.writer_mut().name(name))
                },
                |check, position, local, mark| {
                    if position < closing
                        && let Value::Local(of) = local
                    {
                        let type_ = check.local_type(of);
                        let run = &mut check.elaboration;
                        run.closed.push(crate::local::Closed {
                            name: names[position].unwrap_or("_"),
                            local: of,
                            type_,
                            constant: false,
                            level: Some(run.scope.len() as u32),
                            of_former: false,
                        });
                    }
                    match names.get(position) {
                        Some(name) => check.elaboration.enter(*name, local),
                        None => {
                            binder_entered(check, local);
                            check.elaboration.enter_marked(None, local, mark);
                        }
                    }
                },
                |check, _, asked| {
                    crate::loops::function_body(check, |check| {
                        crate::front::body(check, (asked, None), |check| {
                            crate::loops::body(check, body, asked)
                        })
                    })
                },
            )
        })
    });
    check.caller_ends();
    check.member_ends();
    let run = &mut check.elaboration;
    run.of_statement.self_value = None;
    run.of_statement.self_label = None;
    run.of_statement.self_value_closed = None;
    run.closed.truncate(first_closed);
    walked
}

/// A definition of a cycle walked again, rewritten in a statement of its
/// own: its function calling its definition with a fuel, with its
/// binders and the fuel of its measure, which `maker` makes. Whether it
/// stands.
fn rewritten<'s>(
    check: &mut Elaborator<'s>,
    statements: &[luminus_syntax::Statement<'s>],
    again: &Again<'s>,
    maker: Value,
) -> bool {
    let index = again.source.statement;
    crate::elaboration::start(check, statements[index as usize], index);
    let limits = check.elaboration.kernel.limits();
    check.within(limits);
    check.forming(None);
    let run = &mut check.elaboration;
    let diagnostics = run.logs.diagnostics.len();
    let declared = run.places.len();
    run.of_statement.defining = Some(again.member);
    let first_unknown = crate::elaboration::unknowns(check).len();
    let awaited = check.function_caller_begins(again.member);
    let names = &again.names;
    let count = again.position;
    let node = again.function;
    let fueled = again.fueled;
    let body = crate::definition::body_driven(check, again.member, |check, expected| {
        let depth = check.elaboration.scope.len();
        crate::functions::function_driven(
            check,
            (expected, Some(awaited)),
            None,
            count,
            |check, position| {
                names
                    .get(position)
                    .copied()
                    .flatten()
                    .map(|name| check.writer_mut().name(name))
            },
            |check, position, local, mark| {
                let name = names.get(position).copied().flatten();
                check.elaboration.enter_marked(name, local, mark);
            },
            |check, _, asked| {
                crate::loops::function_body(check, |check| {
                    crate::front::body(check, (asked, None), |check| {
                        let locals: Vec<Value> = check.elaboration.scope[depth..]
                            .iter()
                            .map(|entry| entry.local)
                            .collect();
                        let callee = check.mention(
                            luminus_kernel::Fresh::NEW,
                            luminus_terms::Target::Own(fueled),
                        )?;
                        let subject = check.subject();
                        let called = crate::call::called(
                            check,
                            callee,
                            &subject,
                            count + 1,
                            |check, parameter| {
                                if parameter.position < count {
                                    let Value::Local(local) = locals[parameter.position] else {
                                        return Err(luminus_kernel::Wrong::Malformed.into());
                                    };
                                    let typed =
                                        check.variable(luminus_kernel::Fresh::NEW, local)?;
                                    return crate::expression::checked(
                                        check,
                                        node,
                                        typed,
                                        parameter.expected,
                                    );
                                }
                                let measure = measure_of(check, parameter.expected.type_())?;
                                let value = crate::unify::applied(
                                    check,
                                    luminus_kernel::Callee::Value(maker),
                                    &[measure],
                                )?
                                .0;
                                let typed = check.written_typed(value)?;
                                crate::expression::checked(check, node, typed, parameter.expected)
                            },
                        )?;
                        crate::expression::checked(check, node, called, asked)
                    })
                })
            },
        )
    })
    .and_then(|body| crate::unify::finish(check, first_unknown).map(|()| body));
    check.caller_ends();
    let outcome = body.map(|body| check.writer_mut().rewrite_body(again.member, &body));
    let failed = outcome.is_err();
    let whole = crate::definition::statement_ends(check, outcome, diagnostics, declared);
    verdicts_only(check, diagnostics);
    if failed {
        check.writer_mut().assume(again.member);
    }
    whole
}

/// The function a value is, under its mark, where it is one written
/// with its body: a function with its binders, or a lambda whose
/// parameters are names.
fn own_function(
    statement: luminus_syntax::Statement<'_>,
    value: luminus_syntax::Node,
) -> Option<luminus_syntax::Node> {
    let form = match crate::marks::marking(statement, value) {
        crate::marks::Marking::Kind(_, operand) => operand,
        _ => value,
    };
    let walked = match statement.expression(form) {
        luminus_syntax::Expression::Function { body: Some(_), .. } => true,
        luminus_syntax::Expression::Lambda { mut parameters, .. } => parameters.all(|parameter| {
            matches!(
                statement.pattern(parameter),
                luminus_syntax::Pattern::Name(_)
            )
        }),
        _ => false,
    };
    walked.then_some(form)
}

/// The body of the function a definition is (`own_function`).
fn function_body(
    statement: luminus_syntax::Statement<'_>,
    function: luminus_syntax::Node,
) -> Option<luminus_syntax::Node> {
    match statement.expression(function) {
        luminus_syntax::Expression::Function { body, .. } => body,
        luminus_syntax::Expression::Lambda { body, .. } => Some(body),
        _ => None,
    }
}
