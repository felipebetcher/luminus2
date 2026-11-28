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
//! (`luminus_terms`, `Stated::logs`): the binder and that member. No rule
//! of the kernel reads it. What reads it writes proofs from the monoid's
//! laws, which the kernel types, so a log that is wrong is refused there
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
//! the elaborator's rule alone: the kernel reads no log, a function that
//! resets one is a valid declaration, and what the kernel holds is that
//! each cast the taking off writes is one. Each step
//! that uses a law is a cast of the token at the place in its type where
//! the law applies, with the law applied there as its proof
//! (`casts::cast_along`); a step by conversion writes nothing. The kernel
//! types each cast, so the walk is trusted for nothing. In a free monoid,
//! as a log of lists is, the entries are unique: left division. The
//! arguments are tried in their order, so no order of paths chooses.
//! The search reads each layer where its step stands, keeping a part of a
//! loop's head its answer rests on; a meeting and a loop's head read it
//! as it stands, since they decide those parts by what it gives
//! (`taken_off`).
//!
//! No comparison fixes the entries a type leaves open: `append(d, done)`
//! against an index computes on what was added, as far as the
//! constructors the program wrote go, so `d` is never solved by unifying
//! the two. The search and a meeting give the entries the taking off
//! found (`tokens/mod.rs`, `found_for_last`; `meetings.rs`, `opened_at`).
//!
//! Sources. Generalization modulo associativity and unit is finitary,
//! not unitary (Cerna and Kutsia, "Unital anti-unification: type and
//! algorithms", FSCD 2020), so a search would have to choose; a log is
//! anchored at a known start, and what is left is one left division in
//! a free monoid, found by a walk. CompCert's traces (`common/Events.v`,
//! `E0`, `Eapp` and their three laws, the tactic `traceEq`) rewrite both
//! sides blindly; here one side is the start, so the walk reassociates
//! only where it is and writes proofs the kernel checks. Mathlib's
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

use luminus_diagnostics::Value as Named;
use luminus_kernel::{BinderPart, DefaultPart, Step, Typed, Value};
use luminus_syntax::{Node, Token};
use luminus_terms::{Kind, Member, Read as _, Target};

use crate::elaboration::{Elab, Elaborator, Stop};
use crate::roles::Role;
use crate::shapes::Stands;

/// Writes the monoid of each log the attribute at `node` names and states
/// the log on the former, whose type is `type_`. A name that is no binder
/// of the former, or one named twice, is LUS1015; a value that is no
/// monoid at the binder's type is refused where it is checked. What the
/// values leave to find is found as the statement's own, after its type:
/// `first` is the first unknown of the statement.
pub(crate) fn declared(
    check: &mut Elaborator<'_>,
    (node, logs): (Node, &[(Token, Node)]),
    (former, type_): (Member, Value),
    first: usize,
) -> Elab<()> {
    let telescope = check.telescope(type_)?;
    let signs = check.signature(&telescope)?;
    let mut named: Vec<usize> = Vec::with_capacity(logs.len());
    for &(name, value) in logs {
        let text = check.elaboration.statement.token_text(name);
        let Some(binder) = signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(text))
            .filter(|binder| !named.contains(binder))
        else {
            return Err(crate::attributes::does_not_fit(check, node));
        };
        named.push(binder);
        let monoid = monoid_member(check, value, type_, binder)?;
        let log = luminus_terms::Log {
            binder: binder as u32,
            monoid: Target::Own(monoid),
        };
        check.writer_mut().state_log(former, log);
    }
    crate::unify::finish(check, first)
}

/// The member a log's monoid is: `function (the binders up to the
/// index) -> Monoid(the index's type)`, its body the value written.
fn monoid_member(
    check: &mut Elaborator<'_>,
    value: Node,
    type_: Value,
    binder: usize,
) -> Elab<Member> {
    let depth = check.elaboration.scope.len();
    let signature = monoid_type(check, value, type_, binder);
    check.elaboration.leave(depth);
    let signature = signature?;
    let asked = check.as_expected(&signature)?;
    crate::expression::lifted_member(check, value, |check, awaited, written| {
        let written = check.written_signature(asked.type_(), written)?;
        let depth = check.elaboration.scope.len();
        let function = crate::functions::function_driven(
            check,
            (asked, Some(awaited)),
            Some(Kind::Erased),
            binder + 1,
            |_, _| None,
            |check, _, local, mark| check.elaboration.enter_marked(None, local, mark),
            |check, _, result| crate::expression::check_against(check, value, result),
        );
        check.elaboration.leave(depth);
        Ok((written, asked.type_(), function?))
    })
}

/// The type of a log's monoid, typed by the rule of a function type: the
/// binders of the former up to `binder`, each of its type there, to the
/// `Monoid` at the type of `binder`. LUS1004 where the run plays no
/// `Monoid`.
fn monoid_type(
    check: &mut Elaborator<'_>,
    value: Node,
    type_: Value,
    binder: usize,
) -> Elab<Typed> {
    let telescope = std::cell::RefCell::new(check.telescope(type_)?);
    let names = check.signature(&telescope.borrow())?;
    // The binders bound so far, which each next binder's type reads, and
    // the type of each.
    let bound = std::cell::RefCell::new(Vec::with_capacity(binder + 1));
    let types = std::cell::RefCell::new(Vec::with_capacity(binder + 1));
    let (typed, _) = crate::signatures::function_type_driven(
        check,
        binder + 1,
        Some(Kind::Erased),
        (None, None),
        |check, position, _| {
            given(check, &mut telescope.borrow_mut(), &bound.borrow())?;
            let type_ = check.parameter(&telescope.borrow())?;
            types.borrow_mut().push(type_);
            let name = names[position]
                .name
                .as_deref()
                .map(|name| check.writer_mut().name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark: None,
                constant: false,
                type_: check.written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| {
            check.elaboration.enter(None, local);
            bound.borrow_mut().push(local);
        },
        |check, _| {
            let index = types.borrow()[binder];
            let Some(monoid) = crate::expression::role_value(check, Role::Monoid)? else {
                return Err(no_monoid(check, value));
            };
            let (applied, _) =
                crate::unify::applied(check, luminus_kernel::Callee::Value(monoid), &[index])?;
            Ok(check.written_typed(applied)?)
        },
    )?;
    Ok(typed)
}

/// Gives the former's telescope each binder bound since it was last
/// given one.
fn given(
    check: &mut Elaborator<'_>,
    telescope: &mut luminus_kernel::Telescope,
    bound: &[Value],
) -> Elab<()> {
    for &local in &bound[telescope.given() as usize..] {
        crate::unify::give_fitted(check, telescope, local)?;
    }
    Ok(())
}

/// The type of a former of the block in work, read off its value.
pub(crate) fn former_type(check: &mut Elaborator<'_>, former: Member) -> Elab<Value> {
    let value = check.computed_value(|check| {
        Ok::<_, Stop>(check.mention(luminus_kernel::Fresh::NEW, Target::Own(former))?)
    })?;
    Ok(check
        .type_of_value(value)?
        .ok_or(luminus_kernel::Wrong::Malformed)?)
}

/// LUS1004 where a log is declared and the run plays no `Monoid`.
fn no_monoid(check: &mut Elaborator<'_>, value: Node) -> Stop {
    check.elaboration.error_found_by(
        luminus_diagnostics::Code::UnknownName,
        "library.md#roles",
        crate::elaboration::node(value),
        luminus_diagnostics::Message::new(
            "a log grows by a `{role}`, and this run does not play that role",
        )
        .with("role", Named::Text("Monoid".to_owned())),
    )
}

/// A log of the former of a token type, at the token's arguments: the
/// position of its index among them, the type of the index, and the
/// fields of its monoid there.
#[derive(Clone, Copy)]
pub(crate) struct Log {
    pub(crate) position: usize,
    pub(crate) of: Value,
    unit: Value,
    join: Value,
    unit_right: Value,
    associative: Value,
}

/// The logs the former of a token type states, with the former and its
/// arguments; none for a type that is no former applied.
fn stated<'s>(
    check: &mut Elaborator<'s>,
    type_: Value,
) -> Elab<
    Option<(
        luminus_kernel::Mentioned<'s>,
        luminus_kernel::Arguments,
        Vec<luminus_terms::Log>,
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
            .writer()
            .stated(of.member)
            .map(|stated| stated.logs.to_vec())
            .unwrap_or_default(),
    };
    Ok(Some((of, arguments, stated)))
}

/// Whether the former of a token type declares a log: what `logs_of`
/// reads, with no monoid made. O(1) past the reading of the type's head.
pub(crate) fn declares_log(check: &mut Elaborator<'_>, type_: Value) -> Elab<bool> {
    Ok(stated(check, type_)?.is_some_and(|(_, _, logs)| !logs.is_empty()))
}

impl Log {
    /// The unit of its monoid.
    pub(crate) fn unit(&self) -> Value {
        self.unit
    }
}

/// The logs the former of a token type declares, at its arguments; none
/// for a type that is no former applied. O(the logs, and the binders
/// before each).
pub(crate) fn logs_of(check: &mut Elaborator<'_>, type_: Value) -> Elab<Vec<Log>> {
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
        if position >= arguments.count() {
            continue;
        }
        let function = check.computed_value(|check| match block {
            Some(block) => crate::resolve::member(check, block, monoid),
            None => Ok(check.mention(luminus_kernel::Fresh::NEW, Target::Own(monoid))?),
        })?;
        let mut before = Vec::with_capacity(position + 1);
        for at in 0..=position {
            before.push(check.argument_at(arguments, at)?);
        }
        let (monoid, _) =
            crate::unify::applied(check, luminus_kernel::Callee::Value(function), &before)?;
        let index = check.argument_at(arguments, position)?;
        let Some(of) = check.type_of_value(index)? else {
            continue;
        };
        logs.push(Log {
            position,
            of,
            unit: check.field_of(monoid, 0)?,
            join: check.field_of(monoid, 1)?,
            unit_right: check.field_of(monoid, 3)?,
            associative: check.field_of(monoid, 4)?,
        });
    }
    Ok(logs)
}

/// The entries a path added to the start of a log, and the casts that
/// show its index is the start joined with them.
pub(crate) struct Taken {
    pub(crate) entry: Value,
    pub(crate) steps: Vec<crate::casts::Along>,
}

/// `join(a, b)` of a log.
pub(crate) fn joined(check: &mut Elaborator<'_>, log: &Log, a: Value, b: Value) -> Elab<Value> {
    Ok(crate::unify::applied(check, luminus_kernel::Callee::Value(log.join), &[a, b])?.0)
}

/// An argument of an application, by its position and its value.
pub(crate) type Placed = (usize, Value);

/// `value` read as `join(a, b)`, as it stands: two of its arguments of
/// the index's type, in their order, whose `join` converts with it, by
/// their positions and values.
pub(crate) fn as_join(
    check: &mut Elaborator<'_>,
    stands: Stands,
    log: &Log,
    value: Value,
) -> Elab<Option<(Placed, Placed)>> {
    let Some((_, arguments)) = check.application(value)? else {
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
    check: &mut Elaborator<'_>,
    stands: Stands,
    log: &Log,
    arguments: &[Value],
) -> Elab<Vec<usize>> {
    let mut positions = Vec::with_capacity(arguments.len());
    for (position, &argument) in arguments.iter().enumerate() {
        if let Some(type_) = check.type_of_value(argument)?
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
pub(crate) fn taken_off(
    check: &mut Elaborator<'_>,
    stands: Stands,
    log: &Log,
    start: Value,
    (index, path): (Value, &[Step]),
) -> Elab<Option<Taken>> {
    let taking = |check: &mut Elaborator<'_>| {
        let mut steps = Vec::new();
        let entry =
            check.nested(|check| layer(check, stands, log, start, (index, path), &mut steps))?;
        Ok(entry.map(|entry| Taken { entry, steps }))
    };
    match stands {
        Stands::AsItStands => taking(check),
        Stands::WhereTheStepStands => crate::heads::where_it_stands(check, taking),
    }
}

/// Whether two values convert, read where `stands` says: where the step
/// stands, through the door that keeps a part of a loop's head the answer
/// rests on; as it stands, with such a part counted as differing.
fn converts(check: &mut Elaborator<'_>, stands: Stands, left: Value, right: Value) -> Elab<bool> {
    match stands {
        Stands::AsItStands => check.converts_with_parts_open(left, right),
        Stands::WhereTheStepStands => check.converts_as_it_stands(left, right),
    }
}

/// How a candidate's index at a log answers a request's.
pub(crate) enum Answers {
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
/// with the entries (`request.rs`, `matching`).
pub(crate) fn answers(
    check: &mut Elaborator<'_>,
    log: &Log,
    (asked, theirs): (Value, Value),
    bound: &mut crate::tokens::Bound,
) -> Elab<Answers> {
    let stands = Stands::WhereTheStepStands;
    let Some(((_, start), (at, rest))) = as_join(check, stands, log, asked)? else {
        return Ok(Answers::NoJoin);
    };
    if crate::tokens::is_open(check, start)? {
        return Ok(Answers::NoJoin);
    }
    let path = [Step::Unfold, Step::Argument(log.position as u32)];
    let Some(taken) = taken_off(check, stands, log, start, (theirs, &path))? else {
        return Ok(Answers::NotHeld(start));
    };
    if crate::tokens::matching(check, rest, taken.entry, bound)? == crate::tokens::Matched::No {
        return Ok(Answers::Apart);
    }
    let index = check.replaced(asked, &[Step::Argument(at as u32)], taken.entry)?;
    Ok(Answers::Found(index, rest, taken))
}

/// LUS2001 where an index at a log does not hold the start a type asks
/// it to grow from (`language/syntax.md`, Where paths meet, Logs).
pub(crate) fn not_held(
    check: &mut Elaborator<'_>,
    at: crate::names::At,
    (index, start): (Value, Value),
) -> Stop {
    let index = crate::printer::printed(check, index);
    let start = crate::printer::printed(check, start);
    check.elaboration.error_found_by(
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
    check: &mut Elaborator<'_>,
    stands: Stands,
    log: &Log,
    start: Value,
    (index, path): (Value, &[Step]),
    steps: &mut Vec<crate::casts::Along>,
) -> Elab<Option<Value>> {
    // The start itself: nothing was added.
    if converts(check, stands, index, start)? {
        let whole = joined(check, log, start, log.unit)?;
        if !converts(check, stands, whole, index)? {
            let (proof, _) = crate::unify::applied(
                check,
                luminus_kernel::Callee::Value(log.unit_right),
                &[start],
            )?;
            steps.push(crate::casts::Along {
                path: path.to_vec(),
                of: log.of,
                to: whole,
                proof,
            });
        }
        return Ok(Some(log.unit));
    }
    let Some((_, arguments)) = check.application(index)? else {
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
        let (proof, _) = crate::unify::applied(
            check,
            luminus_kernel::Callee::Value(log.associative),
            &[start, entry, b],
        )?;
        steps.push(crate::casts::Along {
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
        let variable = Value::Local(check.proof_binder(log.of));
        let over = check.replaced(index, &at, variable)?;
        let whole = joined(check, log, start, over)?;
        let variable_joined = joined(check, log, start, variable)?;
        let through = check.replaced(index, &at, variable_joined)?;
        if converts(check, stands, whole, through)? {
            return Ok(Some(check.replaced(index, &at, entry)?));
        }
        steps.truncate(mark);
    }
    Ok(None)
}
