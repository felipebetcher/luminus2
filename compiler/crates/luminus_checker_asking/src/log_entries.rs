//! Logs (`language/syntax.md`, Where paths meet, Logs; Definitions,
//! `log`): an index of a former that grows only by the operation `join`
//! of a monoid, a value of the prelude's `Monoid` (the role) at the type
//! of the index.
//!
//! **The declaration.** `#[log(binder = monoid)]` before a former names a
//! binder of it and a value. The value is written as a member of the block
//! of its own, a function of the binders up to the one named, that one
//! with them, to the `Monoid` at that binder's type, so a monoid that reads
//! them, as `list_monoid()` reads the `T` of an `ArrayList`, is the same
//! function at every token of the former. It takes the index too, which it
//! does not read, so that it is a function of one binder at least. The block states the log on the former
//! (`luminus_terms`, `Stated::logs`): the binder and that member. No rule reads it. What reads it writes proofs from the monoid's
//! laws, which the rules type, so a log that is wrong is refused there
//! and makes nothing pass.
//!
//! **The taking off.** Where paths meet, and where a type asks the
//! entries of a log left out, `F(join(t, _))`, the entries a path added
//! to the index `t` are found by taking `t` off the index `x` the path
//! reaches (`taken_off`), one layer of `x` at a time, as it stands:
//!
//! 1. `x` is `t`: the entries are the unit, by the right unit law where
//!    `join(t, unit)` does not convert with `t`.
//! 2. `x` is `join(a, b)`, read off its arguments, each pair asked whether
//!    `join` of them converts with `x`: `t` is taken off `a`, and the
//!    entries are `b` where `a` is `t`, else `join(e, b)` by associativity.
//! 3. `x` is an application with one argument of the type of the index
//!    from which `t` is taken: the entries are `x` with that argument's
//!    entries in its place, where `join(t, x[v])` converts with
//!    `x[join(t, v)]` for a variable `v`: the operation computes through
//!    the layer whatever the entries below are, a part not decided yet
//!    among them. So `.Prepend(.Put, done)`, one step of `append` on what
//!    the program wrote, never on `t`.
//!
//! Anything else holds no `t` that way, and the caller says so: LUS2001,
//! a log only grows (`not_held`), where a type asks the entries, at the
//! end of a meeting whose index differs, and at a call of a loop. That is
//! the checker's rule alone: the rules read no log, a function that
//! resets one is a valid declaration, and what the rules hold is that
//! each cast the taking off writes is one. Each step
//! that uses a law is a cast of the token at the place in its type where
//! the law applies, with the law applied there as its proof
//! (`proof_casts::cast_along`); a step by conversion writes nothing. The rules
//! type each cast, so the walk is trusted for nothing. In a free monoid,
//! as a log of lists is, the entries are unique: left division. The
//! arguments are tried in their order, so no order of paths chooses.
//! The search reads it where its step stands: first with every part of a
//! loop's head open, since entries found so hold whatever a part
//! becomes, and only where it finds none so, through the door that keeps
//! a part the answer rests on (`heads::found_where_it_stands`). A meeting
//! and a loop's head read it as it stands, since they decide those parts
//! by what it gives (`taken_off`).
//!
//! No comparison fixes the entries a type leaves open: `append(d, done)`
//! against an index computes on what was added, as far as the
//! constructors the program wrote go, so `d` is never solved by unifying
//! the two. The search and a meeting give the entries the taking off
//! found (`luminus_checker_tokens`, `call.rs`, `found_for_last`; `luminus_checker`, `opened.rs`, `opened_at`).
//!
//! Sources. Generalization modulo associativity and unit is finitary,
//! not unitary (Cerna and Kutsia, "Unital anti-unification: type and
//! algorithms", FSCD 2020), so a search would have to choose; a log is
//! anchored at a known start, and what is left is one left division in
//! a free monoid, found by a walk. CompCert's traces (`common/Events.v`,
//! `E0`, `Eapp` and their three laws, the tactic `traceEq`) rewrite both
//! sides blindly; here one side is the start, so the walk reassociates
//! only where it is and writes proofs the rules check. Mathlib's
//! `Monoid` and `MulOpposite` hold the laws as fields and the opposite as
//! a definition, as `Monoid` and `opposite` of the prelude do. Iris's
//! monotone lists (`mono_list`) and Ley-Wild and Nanevski's subjective
//! histories (POPL 2013) hold "a log only grows" as ghost state; here it
//! is in the index of a token, and the meeting and the loop's head
//! (`heads.rs`, `join(t0, E)`, a one-step widening of an append-only
//! summary) are what those leave to a written invariant.
//!
//! Time: for each log, the walk of the former's binders up to the one
//! named, and the check of its value. A taking off is O(the layers of `x`
//! above `t`), each O(the arguments squared) conversions, each of the
//! size of the entries the layer adds.

use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::Checker;
use luminus_diagnostics::Value as Named;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::terms::{Kind, Member, Read as _, Target};
use luminus_rules::{BinderPart, DefaultPart, Local, Step, Typed, Value};

use crate::shapes::Stands;
use crate::view::Asking;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::holder::HoldsChecker;
use luminus_names::role_table::Role;

/// The type of a log's monoid, typed by the rule of a function type: the
/// binders of the former up to `binder`, each of its type there, to the
/// `Monoid` at the type of `binder`. LUS1004 where the run plays no
/// `Monoid`.
pub fn monoid_type(
    check: &mut Asking<'_, '_>,
    value: Node,
    type_: Value,
    binder: usize,
) -> Stopping<Typed> {
    let telescope = std::cell::RefCell::new(check.checker.rules.converting().telescope(type_)?);
    let names = check
        .checker
        .rules
        .converting()
        .signature(&telescope.borrow())?;
    // The binders bound so far, which each next binder's type reads, and
    // the type of each.
    let bound = std::cell::RefCell::new(Vec::with_capacity(binder + 1));
    let types = std::cell::RefCell::new(Vec::with_capacity(binder + 1));
    let (typed, _) = crate::function_drivers::function_type_driven(
        check,
        binder + 1,
        Some(luminus_rules::KindStated::Given(Kind::Erased)),
        (None, None),
        |check, position, _| {
            given(check, &mut telescope.borrow_mut(), &bound.borrow())?;
            let type_ = check
                .checker
                .rules
                .converting()
                .parameter(&telescope.borrow())?;
            types.borrow_mut().push(type_);
            let name = names[position]
                .name
                .as_deref()
                .map(|name| check.checker.rules.name(name));
            // Written `ghost`, as the fix of LUS2057 writes it: the
            // monoid takes no value of the former's binders.
            Ok::<_, Stop>(BinderPart {
                name,
                mark: Some(luminus_rules::terms::Class::Ghost),
                constant: false,
                type_: check.checker.rules.writing().written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| {
            check.checker.scope.enter(None, local);
            bound.borrow_mut().push(local);
        },
        |check, _| {
            let index = types.borrow()[binder];
            let monoid = check.checker.needed(
                Role::Monoid,
                luminus_checker_state::checker::node(value),
                "a log, which grows by a monoid,",
            )?;
            let monoid = crate::library::value(check, monoid)?;
            let (applied, _) =
                crate::unify::applied(check, luminus_rules::Callee::Value(monoid), &[index])?;
            Ok(check.checker.rules.writing().written_typed(applied)?)
        },
    )?;
    Ok(typed)
}

/// Gives the former's telescope each binder bound since it was last
/// given one.
fn given(
    check: &mut Asking<'_, '_>,
    telescope: &mut luminus_rules::Telescope,
    bound: &[Local],
) -> Stopping<()> {
    for &local in &bound[telescope.given() as usize..] {
        crate::unify::give_fitted(check, telescope, local.into())?;
    }
    Ok(())
}

/// The type of a former of the block in work, read off its value.
pub fn former_type(check: &mut Asking<'_, '_>, former: Member) -> Stopping<Value> {
    let value = check.computed_value(|check| {
        Ok::<_, Stop>(
            check
                .typing()
                .mention(luminus_rules::Fresh::NEW, Target::Own(former))?,
        )
    })?;
    Ok(check
        .typing()
        .type_of_value(value)?
        .ok_or(luminus_rules::Wrong::malformed())?)
}

/// A log of the former of a token type, at the token's arguments: the
/// position of its index among them, the type of the index, and the
/// fields of its monoid there.
#[derive(Clone, Copy)]
pub struct Log {
    pub position: usize,
    pub of: Value,
    unit: Value,
    join: Value,
    unit_right: Value,
    associative: Value,
}

/// The logs the former of a token type states, with the former and its
/// arguments; none for a type that is no former applied.
// tidy(decides stated_logs): the logs of a token's former, which `logs_of` makes the monoids of at
// its arguments and `log_positions` reads the positions of
fn stated<'s>(
    check: &mut Asking<'_, 's>,
    type_: Value,
) -> Stopping<
    Option<(
        luminus_rules::Mentioned<'s>,
        luminus_rules::Arguments,
        Vec<luminus_rules::terms::Log>,
    )>,
> {
    let Some((of, Some(arguments))) =
        crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
    else {
        return Ok(None);
    };
    let stated = match of.block {
        Some(block) => block
            .stated(of.member)
            .map(|stated| stated.logs.to_vec())
            .unwrap_or_default(),
        None => check
            .checker
            .rules
            .writer()
            .stated(of.member)
            .map(|stated| stated.logs.to_vec())
            .unwrap_or_default(),
    };
    Ok(Some((of, arguments, stated)))
}

/// The positions among its binders of the logs the former of a token
/// type declares: what `logs_of` reads, with no monoid made. O(the logs)
/// past the reading of the type's head.
pub fn log_positions(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Vec<usize>> {
    Ok(stated(check, type_)?.map_or_else(Vec::new, |(_, _, logs)| {
        logs.iter().map(|log| log.binder as usize).collect()
    }))
}

impl Log {
    /// The unit of its monoid.
    pub fn unit(&self) -> Value {
        self.unit
    }
}

/// The logs the former of a token type declares, at its arguments; none
/// for a type that is no former applied. O(the logs, and the binders
/// before each).
pub fn logs_of(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Vec<Log>> {
    let Some((of, arguments, stated)) = stated(check, type_)? else {
        return Ok(Vec::new());
    };
    let block = of.block;
    let mut logs = Vec::with_capacity(stated.len());
    for log in stated {
        let Target::Own(monoid) = log.monoid else {
            continue;
        };
        let position = log.binder as usize;
        if position >= arguments.count() as usize {
            continue;
        }
        let function = check.computed_value(|check| match block {
            Some(block) => luminus_checker_state::resolve::member(check.checker, block, monoid),
            None => Ok(check
                .typing()
                .mention(luminus_rules::Fresh::NEW, Target::Own(monoid))?),
        })?;
        let mut before = Vec::with_capacity(position + 1);
        for at in 0..=position {
            before.push(
                check
                    .checker
                    .rules
                    .converting()
                    .argument_at(arguments, at as u32)?,
            );
        }
        let (monoid, _) =
            crate::unify::applied(check, luminus_rules::Callee::Value(function), &before)?;
        let index = check
            .checker
            .rules
            .converting()
            .argument_at(arguments, position as u32)?;
        let Some(of) = check.typing().type_of_value(index)? else {
            continue;
        };
        logs.push(Log {
            position,
            of,
            unit: check.typing().field_of(monoid, 0)?,
            join: check.typing().field_of(monoid, 1)?,
            unit_right: check.typing().field_of(monoid, 3)?,
            associative: check.typing().field_of(monoid, 4)?,
        });
    }
    Ok(logs)
}

/// The entries a path added to the start of a log, and the casts that
/// show its index is the start joined with them.
pub struct Taken {
    pub entry: Value,
    pub steps: Vec<crate::heads::Along>,
}

/// The proof of the law of associativity of a log's monoid at `a`, `b`
/// and `c`: `join(join(a, b), c) == join(a, join(b, c))`.
pub(crate) fn associated(
    check: &mut Asking<'_, '_>,
    log: &Log,
    [a, b, c]: [Value; 3],
) -> Stopping<Value> {
    Ok(crate::unify::applied(
        check,
        luminus_rules::Callee::Value(log.associative),
        &[a, b, c],
    )?
    .0)
}

/// `join(a, b)` of a log.
pub fn joined(check: &mut Asking<'_, '_>, log: &Log, a: Value, b: Value) -> Stopping<Value> {
    Ok(crate::unify::applied(check, luminus_rules::Callee::Value(log.join), &[a, b])?.0)
}

/// An argument of an application, by its position and its value.
type Placed = (usize, Value);

/// `value` read as `join(a, b)`, as it stands: two of its arguments of
/// the index's type, in their order, whose `join` converts with it, by
/// their positions and values.
fn as_join(
    check: &mut Asking<'_, '_>,
    stands: Stands,
    log: &Log,
    value: Value,
) -> Stopping<Option<(Placed, Placed)>> {
    let Some((_, arguments)) = check.typing().application(value)? else {
        return Ok(None);
    };
    let of_index = indexed(check, stands, log, &arguments)?;
    for &first in &of_index {
        for &second in &of_index {
            if first == second {
                continue;
            }
            let (a, b) = (arguments[first], arguments[second]);
            let join = joined(check, log, a, b)?;
            if converts(check, stands, join, value)? {
                return Ok(Some(((first, a), (second, b))));
            }
        }
    }
    Ok(None)
}

/// The positions of the arguments of the index's type.
fn indexed(
    check: &mut Asking<'_, '_>,
    stands: Stands,
    log: &Log,
    arguments: &[Value],
) -> Stopping<Vec<usize>> {
    let mut positions = Vec::with_capacity(arguments.len());
    for (position, &argument) in arguments.iter().enumerate() {
        if let Some(type_) = check.typing().type_of_value(argument)?
            && converts(check, stands, type_, log.of)?
        {
            positions.push(position);
        }
    }
    Ok(positions)
}

/// The entries `index` adds to `start` (the top of this module), with
/// the casts at `path`, the place of the index in the token's type, that
/// show it is `join(start, entries)`; none where it is not so. Read where
/// `stands` says: where the step stands for the search, which chooses a
/// candidate by it, so a part of a loop's head it rests on is kept; as it
/// stands where a meeting or a loop's head decides its parts by what it
/// gives, so a part it would rest on is not known to be the start there
/// and stays to decide.
pub fn taken_off(
    check: &mut Asking<'_, '_>,
    stands: Stands,
    log: &Log,
    start: Value,
    (index, path): (Value, &[Step]),
) -> Stopping<Option<Taken>> {
    let taking = |check: &mut Asking<'_, '_>, stands: Stands| {
        let mut steps = Vec::new();
        let entry =
            check.nested(|check| layer(check, stands, log, start, (index, path), &mut steps))?;
        Ok(entry.map(|entry| Taken { entry, steps }))
    };
    match stands {
        Stands::AsItStands => taking(check, stands),
        Stands::WhereTheStepStands => crate::heads::found_where_it_stands(check, taking),
    }
}

/// Whether two values convert, read where `stands` says: where the step
/// stands, through the door that keeps a part of a loop's head the answer
/// rests on; as it stands, with such a part counted as differing.
// tidy(decides converts_with_parts_open): the taking off of a log's start where a meeting or a head
// decides its parts by it
fn converts(
    check: &mut Asking<'_, '_>,
    stands: Stands,
    left: Value,
    right: Value,
) -> Stopping<bool> {
    match stands {
        Stands::AsItStands => check.converts_with_parts_open(left, right),
        Stands::WhereTheStepStands => check.converts_where_it_stands(left, right),
    }
}

/// How a candidate's index at a log answers a request's.
pub enum Answers {
    /// The request's index is no `join(t, u)` with `t` fixed: it is
    /// matched as any argument.
    NoJoin,
    /// The candidate's index does not hold `t` under entries: a log only
    /// grows (LUS2001, `not_held`).
    NotHeld(Value),
    /// The entries do not match `u`.
    Apart,
    /// The request's index with the entries in the place of `u`, which
    /// the candidate is cast to; `u`; and what was taken off.
    Found(Value, Value, Taken),
}

/// A request's index at a log, `join(t, u)` with `t` fixed, answered by
/// a candidate's: `t` taken off the candidate's index, and `u` matched
/// with the entries (`token_requests.rs`, `matching`).
pub fn answers(
    check: &mut Asking<'_, '_>,
    log: &Log,
    (asked, theirs): (Value, Value),
    bound: &mut crate::token_requests::Bound,
) -> Stopping<Answers> {
    let stands = Stands::WhereTheStepStands;
    let Some(((_, start), (at, rest))) = as_join(check, stands, log, asked)? else {
        return Ok(Answers::NoJoin);
    };
    if crate::token_requests::is_open(check, start)? {
        return Ok(Answers::NoJoin);
    }
    let path = [Step::Unfold, Step::Argument(log.position as u32)];
    let Some(taken) = taken_off(check, stands, log, start, (theirs, &path))? else {
        return Ok(Answers::NotHeld(start));
    };
    if crate::token_requests::matching(check, rest, taken.entry, bound)?
        == crate::token_requests::Matched::No
    {
        return Ok(Answers::Apart);
    }
    let index = check
        .typing()
        .replaced(asked, &[Step::Argument(at as u32)], taken.entry)?;
    Ok(Answers::Found(index, rest, taken))
}

/// LUS2001 where an index at a log does not hold the start a type asks
/// it to grow from (`language/syntax.md`, Where paths meet, Logs).
pub fn not_held(
    check: &mut Checker<'_>,
    at: luminus_names::names::At,
    (index, start): (Value, Value),
) -> Stop {
    let index = luminus_checker_report::printer::printed(check, index);
    let start = luminus_checker_report::printer::printed(check, start);
    check.error_found_by(
        luminus_diagnostics::Code::TypeMismatch,
        "syntax.md#where-paths-meet",
        at,
        luminus_diagnostics::Message::new(
            "a log only grows: the index `{index}` does not hold `{start}` under what this path added to it",
        )
        .with("index", Named::Text(index))
        .with("start", Named::Text(start)),
    )
}

/// One layer of the taking off: the entries, with the casts it needs
/// added to `steps`.
fn layer(
    check: &mut Asking<'_, '_>,
    stands: Stands,
    log: &Log,
    start: Value,
    (index, path): (Value, &[Step]),
    steps: &mut Vec<crate::heads::Along>,
) -> Stopping<Option<Value>> {
    // The start itself: nothing was added.
    if converts(check, stands, index, start)? {
        let whole = joined(check, log, start, log.unit)?;
        if !converts(check, stands, whole, index)? {
            let (proof, _) = crate::unify::applied(
                check,
                luminus_rules::Callee::Value(log.unit_right),
                &[start],
            )?;
            steps.push(crate::heads::Along {
                path: path.to_vec(),
                of: log.of,
                to: whole,
                proof,
            });
        }
        return Ok(Some(log.unit));
    }
    let Some((_, arguments)) = check.typing().application(index)? else {
        return Ok(None);
    };
    // A join: the start is taken off its left side.
    if let Some(((left, a), (_, b))) = as_join(check, stands, log, index)? {
        if converts(check, stands, a, start)? {
            return Ok(Some(b));
        }
        let inner: Vec<Step> = path
            .iter()
            .copied()
            .chain([Step::Argument(left as u32)])
            .collect();
        let Some(entry) =
            check.nested(|check| layer(check, stands, log, start, (a, &inner), steps))?
        else {
            return Ok(None);
        };
        let regrouped = joined(check, log, entry, b)?;
        let to = joined(check, log, start, regrouped)?;
        let proof = associated(check, log, [start, entry, b])?;
        steps.push(crate::heads::Along {
            path: path.to_vec(),
            of: log.of,
            to,
            proof,
        });
        return Ok(Some(regrouped));
    }
    // One argument of the index's type holds the start: what the
    // operation computes on the constructors the program wrote.
    for position in indexed(check, stands, log, &arguments)? {
        let argument = arguments[position];
        let at = [Step::Argument(position as u32)];
        let inner: Vec<Step> = path.iter().copied().chain(at).collect();
        let mark = steps.len();
        let Some(entry) =
            check.nested(|check| layer(check, stands, log, start, (argument, &inner), steps))?
        else {
            steps.truncate(mark);
            continue;
        };
        // The operation computes through the layer the program wrote:
        // `join(start, x[v]) = x[join(start, v)]` for a variable `v`, so for
        // the entries below, whatever is not decided in them yet, and the
        // index as the casts before leave it, `x[join(start, entry)]`, is
        // the start joined with `x[entry]`.
        let variable = Value::local(check.checker.rules.writing().proof_binder(log.of));
        let over = check.typing().replaced(index, &at, variable)?;
        let whole = joined(check, log, start, over)?;
        let variable_joined = joined(check, log, start, variable)?;
        let through = check.typing().replaced(index, &at, variable_joined)?;
        if converts(check, stands, whole, through)? {
            return Ok(Some(check.typing().replaced(index, &at, entry)?));
        }
        steps.truncate(mark);
    }
    Ok(None)
}
