//! `Valid(T, bytes)`: that a list of contents of `Byte` is a value of
//! `T` (`language/proofs.md`, `Valid`).
//!
//! A hole of it is decided by its decider (`deciders.rs`), and is the one
//! constructor of `Valid` at a value and a
//! proof of each field, a term the kernel checks as any term: no rule of
//! `Valid` is in the kernel. The value is read off the bytes, and each
//! proof is found by `proved`, so the fields are read off the type of the
//! constructor and nothing here names them:
//!
//! - where the bytes are `to_bytes(item)` at the type of `item`, the
//!   value is `item`, `long` is `length_of_bytes_is_size` and `read` is
//!   `to_bytes_reads_back`;
//! - otherwise the bytes are evaluated a cell at a time to their weak
//!   head, so `append`, `replicate`, `fit`, `serialize` and `to_bytes` at
//!   another type are read by their definitions, and the value is read by
//!   the layout of `T`: an integer from closed numbers, a `Byte` the byte,
//!   an address `address_as(of, T = T)` of the eight pieces of `of` in
//!   order, a record its constructor or its tuple, a type of several
//!   constructors the one its tag names in closed numbers, or at the niche
//!   shape the one its niche names, else the one held, and an array its
//!   cells, whose proof is `read_cells_make_valid_array`; the proofs of
//!   `whole` and `read` are by computation with `numbers_read_as_integer`
//!   for an integer and `pieces_of_retyped_address_are_same` for an
//!   address;
//! - bytes that are `contents(numbers(values))`, whose count a fact
//!   gives, are read at an index: an integer as `from_numbers` of the
//!   numbers there, by `numbers_at_read_as_integer`, a byte as
//!   `number_at`, by `number_at_reads_as_byte`.
//!
//! `proved` is proof by computation (proof by reflection, as Rocq's
//! `decide`): `Reads`, `whole`, `Bounded` and `Filled` are definitions of
//! the library over `layout(T)` and `rep(value)`, which the kernel
//! computes (`rep.rs`), so a goal is a fact in scope, a type of one
//! value, an equation whose sides convert, a tuple of goals, `Filled` and
//! `FilledCells` as `contents.rs` decides them, or a goal of decided
//! arithmetic or equality.
//!
//! LUS3005 where the hole fails, naming what failed.
//!
//! A hole of `Kept` is `.Alone` where the type is whole and the part is
//! 1, each field by computation, and otherwise `.Exact` at the value the
//! bytes are read as, `Valid` of them giving the value and that it is
//! filled, and `bytes_of_valid_value` that its bytes are those (`kept`).
//!
//! Not read yet: `Plain`, a tag read from a `u8` of the scope, and bytes
//! written out before a stretch of numbers (phase 24).
//!
//! Time: the cost follows the layout of `T` and the bytes as written, not
//! the count of an array: `to_bytes(item)` at its own type is three
//! lemmas; bytes written out, or computed, cost each cell one weak head,
//! read in a loop, and the nodes of the layout; numbers read at an index
//! cost a lemma for each scalar. Each goal is a comparison of its two
//! sides, which computes the definitions it reads. The proof of `read` of
//! an array of many cells over bytes written one by one is a tuple a cell
//! deep, which the kernel types nesting once a cell: its stack bounds it,
//! and refuses past that bound.

use std::cell::RefCell;

use luminus_kernel::{LayoutNode, LiteralShape, ProofPart, ProofStep, ScalarKind, Shape, Value};
use luminus_terms::{Declaration, Read, Target};

use luminus_diagnostics::{Code, Message, Value as Named};

use crate::contents;
use crate::deciders::{Answer, Failure, Goal, Proof};
use crate::elaboration::{Elab, Elaborator};
use crate::names::At;
use crate::roles::Role;

/// The decider of `Valid(T, bytes)` (`deciders.rs`).
pub(crate) fn valid(check: &mut Elaborator<'_>, goal: &Goal<'_>) -> Elab<Answer> {
    let parts = Parts::of(goal);
    let (own, at) = (&parts, goal.at());
    let Some((constructor, held, bytes)) = asked(check, goal.type_())? else {
        return Ok(Answer::NotMine);
    };
    for part in [held, bytes] {
        if let Some(on) = check.waits_on(part)? {
            return Ok(Answer::Waits(on));
        }
    }
    Ok(
        match valid_proof(check, own, at, constructor, (held, bytes))? {
            Ok(proof) => parts.proof(proof),
            Err(reason) => fails("Valid", reason),
        },
    )
}

/// LUS3005: a hole of `Valid` or `Kept` fails, for this reason.
fn fails(asked: &str, reason: &str) -> Answer {
    Answer::Fails(Failure::refuted(
        Code::ValidFails,
        "proofs.md#valid",
        Message::new("`{asked}` fails: {reason}")
            .with("asked", Named::Text(asked.to_owned()))
            .with("reason", Named::Text(reason.to_owned())),
    ))
}

/// A proof of `Valid(T, bytes)`, or why there is none.
fn valid_proof(
    check: &mut Elaborator<'_>,
    own: &Parts<'_, '_>,
    at: At,
    constructor: Target,
    (held, bytes): (Value, Value),
) -> Elab<Found> {
    match to_bytes_item(check, held, bytes)? {
        Some(item) => of_value(check, own, at, constructor, (held, bytes), item),
        None => read(check, own, at, constructor, (held, bytes)),
    }
}

/// A hole of `Kept(T, bytes, part)` (`language/proofs.md`, `Kept`):
/// `.Alone` where the type is whole and the part is 1, and otherwise
/// `.Exact` at the value the bytes are read as, `Valid` of them giving
/// the value and that it is filled, and `bytes_of_valid_value` that its
/// bytes are those. LUS3005 where none holds.
pub(crate) fn kept(check: &mut Elaborator<'_>, goal: &Goal<'_>) -> Elab<Answer> {
    let parts = Parts::of(goal);
    let (own, type_, at) = (&parts, goal.type_(), goal.at());
    let (Some((block, kept)), Some((valid_block, valid))) = (
        check.elaboration.role(Role::Kept),
        check.elaboration.role(Role::Valid),
    ) else {
        return Ok(Answer::NotMine);
    };
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(asked, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(Answer::NotMine);
    };
    if asked.member != kept
        || !asked
            .block
            .is_some_and(|asked| std::sync::Arc::ptr_eq(asked, block))
        || arguments.count() != 3
    {
        return Ok(Answer::NotMine);
    }
    let (held, bytes, part) = (
        check.argument_at(arguments, 0)?,
        check.argument_at(arguments, 1)?,
        check.argument_at(arguments, 2)?,
    );
    for value in [held, bytes, part] {
        if let Some(on) = check.waits_on(value)? {
            return Ok(Answer::Waits(on));
        }
    }
    let Some(constructors) =
        check
            .elaboration
            .constructors(Some(block), kept)
            .map(|constructors| {
                constructors
                    .iter()
                    .map(|constructor| constructor.member)
                    .collect::<Vec<_>>()
            })
    else {
        return Ok(Answer::NotMine);
    };
    let [alone, exact] = constructors[..] else {
        return Ok(Answer::NotMine);
    };
    // `.Alone`, where the part converts to 1 and the type is whole.
    let alone = check.writer_mut().import(block, alone);
    if let Some(proof) = alone_proved(check, own, at, alone, &[held, bytes, part])? {
        return Ok(parts.proof(proof));
    }
    // `.Exact`, at the value `Valid` of the bytes reads.
    let Some(valid_constructor) = check
        .elaboration
        .constructors(Some(valid_block), valid)
        .and_then(|constructors| constructors.first())
        .map(|constructor| constructor.member)
    else {
        return Ok(Answer::NotMine);
    };
    let valid_constructor = check.writer_mut().import(valid_block, valid_constructor);
    let valid = match valid_proof(check, own, at, valid_constructor, (held, bytes))? {
        Ok(valid) => valid,
        Err(reason) => return Ok(fails("Kept", reason)),
    };
    let Some(same_lemma) = bytes_member(check, Role::BytesOfValidValue) else {
        return Ok(fails("Kept", NO_LIBRARY));
    };
    let value = check.field_of(valid, 0)?;
    let whole = check.field_of(valid, 1)?;
    let filled = check.field_of(valid, 3)?;
    let (lemma, declared) =
        crate::unify::applied(check, luminus_kernel::Callee::Member(same_lemma), &[])?;
    // The last binder of the lemma, `pads`, by computation.
    let mut telescope = check
        .telescope(declared)
        .map_err(crate::elaboration::Stop::from)?;
    for value in [held, bytes, valid] {
        crate::unify::give_fitted(check, &mut telescope, value)?;
    }
    let pads = check.parameter(&telescope)?;
    let Some(pads) = proved(check, own, &[], pads, at)? else {
        return Ok(fails("Kept", KEPT_PADS));
    };
    let same = crate::unify::applied(
        check,
        luminus_kernel::Callee::Value(lemma),
        &[held, bytes, valid, pads],
    )?
    .0;
    let exact = check.writer_mut().import(block, exact);
    let (member, _) = crate::unify::applied(check, luminus_kernel::Callee::Member(exact), &[])?;
    let proof = crate::unify::applied(
        check,
        luminus_kernel::Callee::Value(member),
        &[held, bytes, part, value, whole, filled, same],
    )?
    .0;
    Ok(parts.proof(proof))
}

/// The goal a proof of `Valid` or `Kept` is built for, and the steps of
/// the parts of it asked on the way, each named by a local that the
/// values built hold (`Goal::named_part`).
struct Parts<'g, 'a> {
    goal: &'g Goal<'a>,
    steps: RefCell<Vec<ProofStep>>,
}

impl<'g, 'a> Parts<'g, 'a> {
    fn of(goal: &'g Goal<'a>) -> Self {
        Self {
            goal,
            steps: RefCell::new(Vec::new()),
        }
    }

    /// The proof: the steps asked, then the value.
    fn proof(&self, value: Value) -> Answer {
        Answer::Proved(Proof {
            steps: self.steps.take(),
            result: ProofPart::Value(value),
        })
    }

    /// A part of the goal under the hints, named by a local.
    fn named(
        &self,
        check: &mut Elaborator<'_>,
        type_: Value,
        hints: &[Hint],
    ) -> Elab<Option<Value>> {
        let mut steps = self.steps.take();
        let named = self.goal.named_part(check, type_, hints, &mut steps);
        self.steps.replace(steps);
        Ok(named?.ok())
    }
}

const KEPT_PADS: &str = "below part 1 the bytes are to be those of the value exactly, and a byte the layout leaves free is not shown empty";

/// `.Alone` at the values given first: `whole` proved, and `alone` where
/// its sides convert; none otherwise.
fn alone_proved(
    check: &mut Elaborator<'_>,
    own: &Parts<'_, '_>,
    at: At,
    constructor: Target,
    first: &[Value],
) -> Elab<Option<Value>> {
    let (member, declared) =
        crate::unify::applied(check, luminus_kernel::Callee::Member(constructor), &[])?;
    let mut telescope = check
        .telescope(declared)
        .map_err(crate::elaboration::Stop::from)?;
    for value in first {
        crate::unify::give_fitted(check, &mut telescope, *value)?;
    }
    let goal = check.parameter(&telescope)?;
    let Some(whole) = proved(check, own, &[], goal, at)? else {
        return Ok(None);
    };
    crate::unify::give_fitted(check, &mut telescope, whole)?;
    let goal = check.parameter(&telescope)?;
    let Some([of, left, right]) = check.equal_sides(goal)? else {
        return Ok(None);
    };
    if !check.converts_as_it_stands(left, right)? {
        return Ok(None);
    }
    let Some((alone, _)) = contents::reflexive(check, of, left, right)? else {
        return Ok(None);
    };
    let mut given = first.to_vec();
    given.extend([whole, alone]);
    Ok(Some(
        crate::unify::applied(check, luminus_kernel::Callee::Value(member), &given)?.0,
    ))
}

/// The constructor of `Valid`, `T` and the bytes a hole asks.
type Asked = (Target, Value, Value);

/// A proof, or why there is none.
type Found = Result<Value, &'static str>;

/// A proof found while the value was read, with its type: the reading of
/// a scalar that is no closed form, by its lemma, which `proved` takes
/// where a goal is its type.
type Hint = (Value, Value);

/// What reading a value keeps: where the hole stands, and the proofs of
/// the scalars read.
struct Reading<'h, 'o> {
    own: &'o Parts<'o, 'o>,
    at: At,
    hints: &'h mut Vec<Hint>,
}

fn reading<'h, 'o>(own: &'o Parts<'o, 'o>, at: At, hints: &'h mut Vec<Hint>) -> Reading<'h, 'o> {
    Reading { own, at, hints }
}

/// A lemma called at the values given first and at a proof of each
/// binder after them, with its type, kept as a hint; nothing where a
/// binder is not proved.
fn hint(
    check: &mut Elaborator<'_>,
    reading: &mut Reading<'_, '_>,
    name: Role,
    first: &[Value],
) -> Elab<bool> {
    let Some(lemma) = bytes_member(check, name) else {
        return Ok(false);
    };
    let (member, declared) =
        crate::unify::applied(check, luminus_kernel::Callee::Member(lemma), &[])?;
    let mut telescope = check
        .telescope(declared)
        .map_err(crate::elaboration::Stop::from)?;
    let mut given = first.to_vec();
    for value in first {
        crate::unify::give_fitted(check, &mut telescope, *value)?;
    }
    while telescope.given() < telescope.count() {
        let goal = check.parameter(&telescope)?;
        let Some(proof) = proved(check, reading.own, reading.hints, goal, reading.at)? else {
            return Ok(false);
        };
        crate::unify::give_fitted(check, &mut telescope, proof)?;
        given.push(proof);
    }
    let type_ = check.result(&telescope)?;
    let proof = crate::unify::applied(check, luminus_kernel::Callee::Value(member), &given)?.0;
    reading.hints.push((proof, type_));
    Ok(true)
}

/// The constructor of `Valid`, `T` and the bytes, where the type is
/// `Valid(T, bytes)`.
fn asked(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<Asked>> {
    let Some((block, valid)) = check.elaboration.role(Role::Valid) else {
        return Ok(None);
    };
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(asked, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if asked.member != valid
        || !asked
            .block
            .is_some_and(|asked| std::sync::Arc::ptr_eq(asked, block))
        || arguments.count() != 2
    {
        return Ok(None);
    }
    let Some(constructor) = check
        .elaboration
        .constructors(Some(block), valid)
        .and_then(|constructors| constructors.first())
        .map(|constructor| constructor.member)
    else {
        return Ok(None);
    };
    let constructor = check.writer_mut().import(block, constructor);
    let held = check.argument_at(arguments, 0)?;
    let bytes = check.argument_at(arguments, 1)?;
    Ok(Some((constructor, held, bytes)))
}

/// A member of `bytes.lus`, of the file itself or of that module.
fn bytes_member(check: &mut Elaborator<'_>, name: Role) -> Option<Target> {
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    let (block, member) = run.role(name)?;
    Some(writer.import(block, member))
}

/// The item where the bytes are `to_bytes(item)` at a type that converts
/// with `T`, or a call of a definition that opens to that, as
/// `content_bytes(.Initialized(item))` does: each call opened a step at a
/// time until `to_bytes` is met, which is not opened. O(the steps).
fn to_bytes_item(check: &mut Elaborator<'_>, held: Value, bytes: Value) -> Elab<Option<Value>> {
    let Some((block, to_bytes)) = check.elaboration.role(Role::ToBytes) else {
        return Ok(None);
    };
    let mut at = check.read_through(bytes)?;
    let arguments = loop {
        let Value::Neutral(neutral) = at else {
            return Ok(None);
        };
        if let Some((Some(called), member, arguments)) = crate::equality::called(check, neutral)
            && member == to_bytes
            && std::sync::Arc::ptr_eq(called, block)
        {
            break arguments;
        }
        match check.unfold(neutral)? {
            Some(next) if check.read_through(next)? != at => at = check.read_through(next)?,
            _ => return Ok(None),
        }
    };
    if arguments.count() != 2 {
        return Ok(None);
    }
    let of = check.argument_at(arguments, 0)?;
    if !check.converts_as_it_stands(of, held)? {
        return Ok(None);
    }
    Ok(Some(check.argument_at(arguments, 1)?))
}

/// The proof where the bytes are `to_bytes(item)`.
fn of_value(
    check: &mut Elaborator<'_>,
    own: &Parts<'_, '_>,
    at: At,
    constructor: Target,
    (held, bytes): (Value, Value),
    item: Value,
) -> Elab<Found> {
    let (member, declared) =
        crate::unify::applied(check, luminus_kernel::Callee::Member(constructor), &[])?;
    let mut telescope = check
        .telescope(declared)
        .map_err(crate::elaboration::Stop::from)?;
    let mut given = vec![held, bytes, item];
    for value in &given {
        crate::unify::give_fitted(check, &mut telescope, *value)?;
    }
    // `whole` by computation.
    let goal = check.parameter(&telescope)?;
    let Some(whole) = proved(check, own, &[], goal, at)? else {
        return Ok(Err(NOT_WHOLE));
    };
    crate::unify::give_fitted(check, &mut telescope, whole)?;
    given.push(whole);
    // `long` and, last, `read` by the lemmas of `to_bytes`.
    let lemmas = [Role::LengthOfBytesIsSize, Role::ToBytesReadsBack];
    let (Some(long_lemma), Some(read_lemma)) = (
        bytes_member(check, lemmas[0]),
        bytes_member(check, lemmas[1]),
    ) else {
        return Ok(Err(NO_LIBRARY));
    };
    let (long, _) = crate::unify::applied(
        check,
        luminus_kernel::Callee::Member(long_lemma),
        &[held, item],
    )?;
    crate::unify::give_fitted(check, &mut telescope, long)?;
    given.push(long);
    // `filled` and `bounded` as any goal.
    for _ in 0..2 {
        let goal = check.parameter(&telescope)?;
        let Some(proof) = proved(check, own, &[], goal, at)? else {
            return Ok(Err(NOT_FILLED_OR_BOUNDED));
        };
        crate::unify::give_fitted(check, &mut telescope, proof)?;
        given.push(proof);
    }
    let (read, _) = crate::unify::applied(
        check,
        luminus_kernel::Callee::Member(read_lemma),
        &[held, item, whole],
    )?;
    given.push(read);
    Ok(Ok(crate::unify::applied(
        check,
        luminus_kernel::Callee::Value(member),
        &given,
    )?
    .0))
}

const NOT_WHOLE: &str = "no bytes are a value of this type: its layout is not known, or not whole";
const NO_LIBRARY: &str = "the run reaches no `std.bytes` that holds what the proof names";
const NOT_FILLED_OR_BOUNDED: &str =
    "the value is not shown filled, or an address in it is not shown bounded";
const NOT_READ: &str = "the bytes are not read as a value of this type";
const NOT_LONG: &str = "the length of the bytes is not shown to be the size of the type";

/// The proof where the bytes are read as they are written.
fn read(
    check: &mut Elaborator<'_>,
    own: &Parts<'_, '_>,
    at: At,
    constructor: Target,
    (held, bytes): (Value, Value),
) -> Elab<Found> {
    let Some(size) = closed_size(check, held)? else {
        return Ok(Err(NOT_WHOLE));
    };
    if !is_whole(check, held)? {
        return Ok(Err(NOT_WHOLE));
    }
    let cells = match written_cells(check, bytes, size)? {
        Some(written) => Cells::Written(written),
        None => match numbers_of(check, bytes)? {
            Some(values) => Cells::Numbers(values),
            None => return Ok(Err(NOT_LONG)),
        },
    };
    let Some(layout) = layout_of(check, held)? else {
        return Ok(Err(NOT_WHOLE));
    };
    // An array: its cells, and the lemma that reads them.
    if let Some(LayoutNode::Array { element, count }) = check.layout_node(layout)? {
        let Some((element_type, length)) = array_parts(check, held)? else {
            return Ok(Err(NOT_READ));
        };
        let element_size = size_of(check, element)?;
        let Some(element_size) = closed_number(check, element_size)? else {
            return Ok(Err(NOT_WHOLE));
        };
        let Some(count) = closed_number(check, count)? else {
            return Ok(Err(NOT_WHOLE));
        };
        let mut items = Vec::with_capacity(count as usize);
        let mut hints = Vec::new();
        for index in 0..count {
            let start = (index * element_size) as usize;
            let mut reading = reading(own, at, &mut hints);
            let Some(value) = value_at(check, &mut reading, element, element_type, &cells, start)?
            else {
                return Ok(Err(NOT_READ));
            };
            items.push(value);
        }
        let Some(cells_value) = initialized_cells(check, element_type, &items)? else {
            return Ok(Err(NO_LIBRARY));
        };
        let Some(lemma) = bytes_member(check, Role::ReadCellsMakeValidArray) else {
            return Ok(Err(NO_LIBRARY));
        };
        let first = [element_type, length, bytes, cells_value];
        return proved_call(check, own, at, &hints, lemma, &first);
    }
    let mut hints = Vec::new();
    let Some(value) = value_at(
        check,
        &mut reading(own, at, &mut hints),
        layout,
        held,
        &cells,
        0,
    )?
    else {
        return Ok(Err(NOT_READ));
    };
    proved_call(check, own, at, &hints, constructor, &[held, bytes, value])
}

/// A member called at the values given first and at a proof of each
/// binder after them, each found by `proved`.
fn proved_call(
    check: &mut Elaborator<'_>,
    own: &Parts<'_, '_>,
    at: At,
    hints: &[Hint],
    target: Target,
    first: &[Value],
) -> Elab<Found> {
    let (member, declared) =
        crate::unify::applied(check, luminus_kernel::Callee::Member(target), &[])?;
    let mut telescope = check
        .telescope(declared)
        .map_err(crate::elaboration::Stop::from)?;
    let mut given = first.to_vec();
    for value in first {
        crate::unify::give_fitted(check, &mut telescope, *value)?;
    }
    while telescope.given() < telescope.count() {
        let goal = check.parameter(&telescope)?;
        let Some(proof) = proved(check, own, hints, goal, at)? else {
            return Ok(Err(reason(given.len() - first.len())));
        };
        crate::unify::give_fitted(check, &mut telescope, proof)?;
        given.push(proof);
    }
    Ok(Ok(crate::unify::applied(
        check,
        luminus_kernel::Callee::Value(member),
        &given,
    )?
    .0))
}

/// What a field of `Valid` that is not shown says, by its place after
/// the value.
fn reason(field: usize) -> &'static str {
    match field {
        0 => NOT_WHOLE,
        1 => NOT_LONG,
        2 | 3 => NOT_FILLED_OR_BOUNDED,
        _ => NOT_READ,
    }
}

/// A proof of a goal: a fact in scope, `Filled` and `FilledCells` as
/// `contents.rs` decides them, a type of one value, an equation whose
/// sides convert, a tuple of goals, or a goal of decided arithmetic or
/// equality. None where none is found. Nests once for each tuple inside
/// a tuple, which the layout of a type bounds.
fn proved(
    check: &mut Elaborator<'_>,
    own: &Parts<'_, '_>,
    hints: &[Hint],
    goal: Value,
    at: At,
) -> Elab<Option<Value>> {
    check.nested(|check| proved_here(check, own, hints, goal, at))
}

fn proved_here(
    check: &mut Elaborator<'_>,
    own: &Parts<'_, '_>,
    hints: &[Hint],
    goal: Value,
    at: At,
) -> Elab<Option<Value>> {
    for &(proof, type_) in hints {
        if check.converts_as_it_stands(type_, goal)? {
            return Ok(Some(proof));
        }
    }
    if let Some(fact) = contents::fact(check, own.goal, goal)? {
        return Ok(Some(fact));
    }
    if contents::library_call(check, goal, &[Role::Filled, Role::FilledCells])?.is_some() {
        return own.named(check, goal, hints);
    }
    // A value in hand has every address bounded.
    if let Some(call) = bytes_call(check, goal, Role::Bounded)?
        && let [held, value] = call[..]
        && let Value::Local(local) = check.force(value)?
        && matches!(check.in_hand(local), Ok(true))
        && let Some(lemma) = bytes_member(check, Role::HeldBounded)
    {
        let (proof, bounded) =
            crate::unify::applied(check, luminus_kernel::Callee::Member(lemma), &[held, value])?;
        if check.converts_as_it_stands(bounded, goal)? {
            return Ok(Some(proof));
        }
    }
    if let Ok(Some(one)) = check.one_value(goal) {
        return Ok(Some(one));
    }
    if let Some([of, left, right]) = check.equal_sides(goal)?
        && check.converts_as_it_stands(left, right)?
        && let Some((proof, _)) = contents::reflexive(check, of, left, right)?
    {
        return Ok(Some(proof));
    }
    let weak = check.weak_head(goal)?;
    if let (Shape::TupleType, _) = check.shape(weak)? {
        let mut telescope = check.open(weak).map_err(crate::elaboration::Stop::from)?;
        let mut fields = Vec::with_capacity(telescope.count() as usize);
        while telescope.given() < telescope.count() {
            let field = check.parameter(&telescope)?;
            let Some(proof) = proved(check, own, hints, field, at)? else {
                return Ok(None);
            };
            crate::unify::give_fitted(check, &mut telescope, proof)?;
            fields.push(proof);
        }
        return Ok(Some(crate::unify::tuple_at(check, weak, &fields)?));
    }
    let _ = at;
    own.named(check, goal, hints)
}

/// `layout(T)`, as the kernel computes it; none where it is stuck.
fn layout_of(check: &mut Elaborator<'_>, held: Value) -> Elab<Option<Value>> {
    let Some(layout) = contents::library_value(check, Role::LayoutOf, &[held])? else {
        return Ok(None);
    };
    let weak = check.weak_head(layout)?;
    Ok(check.layout_node(weak)?.map(|_| weak))
}

/// The number of the constructor a value is; none where it is no
/// constructor.
fn constructor_number(check: &mut Elaborator<'_>, value: Value) -> Elab<Option<u32>> {
    let weak = check.weak_head(value)?;
    let (Shape::Rigid(mentioned, _), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let declaration = match mentioned.block {
        Some(block) => {
            check
                .elaboration
                .parts_read
                .borrow_mut()
                .push(crate::names::ReadOf {
                    block: std::sync::Arc::clone(block),
                    member: mentioned.member,
                    part: luminus_kernel::Part::Kind,
                });
            block.declaration(mentioned.member)
        }
        None => check.writer().declaration(mentioned.member),
    };
    Ok(match declaration {
        Some(Declaration::Constructor { number, .. }) => Some(number),
        _ => None,
    })
}

/// The number a value is, where it is a closed `Natural`, `.Successor`
/// of one, or an integer of a fixed type, and fits a word. A
/// `.Successor` is read in a loop.
fn closed_number(check: &mut Elaborator<'_>, value: Value) -> Elab<Option<u64>> {
    let mut above = 0u64;
    let mut value = value;
    loop {
        let weak = check.weak_head(value)?;
        match check.shape(weak)?.0 {
            Shape::Literal(literal) => {
                let words = match check.literal(literal) {
                    LiteralShape::Natural { words, .. } => words,
                    LiteralShape::Word {
                        negative: false,
                        words,
                        ..
                    } => words,
                    _ => return Ok(None),
                };
                let number = match words[..] {
                    [] => 0,
                    [low] => u64::from(low),
                    [low, high] => u64::from(low) | (u64::from(high) << 32),
                    _ => return Ok(None),
                };
                return Ok(number.checked_add(above));
            }
            // `.Zero`, or `.Successor` of a number.
            Shape::Rigid(_, None) => return Ok(Some(above)),
            Shape::Rigid(_, Some(arguments)) if arguments.count() == 1 => {
                above = match above.checked_add(1) {
                    Some(above) => above,
                    None => return Ok(None),
                };
                value = check.argument_at(arguments, 0)?;
            }
            _ => return Ok(None),
        }
    }
}

/// Whether `whole(layout(T))` computes to `.Yes`, the first constructor
/// of `Bool`.
fn is_whole(check: &mut Elaborator<'_>, held: Value) -> Elab<bool> {
    let Some(layout) = layout_of(check, held)? else {
        return Ok(false);
    };
    let Some(whole) = bytes_member(check, Role::Whole) else {
        return Ok(false);
    };
    let whole = crate::unify::applied(check, luminus_kernel::Callee::Member(whole), &[layout])?.0;
    Ok(constructor_number(check, whole)? == Some(luminus_kernel::enumerations::Bool::Yes.number()))
}

/// `size(T)` as a closed number.
fn closed_size(check: &mut Elaborator<'_>, held: Value) -> Elab<Option<u64>> {
    let Some(layout) = layout_of(check, held)? else {
        return Ok(None);
    };
    let size = size_of(check, layout)?;
    closed_number(check, size)
}

/// `size(T)`, `size_of(layout(T))`, as a value, closed or not.
pub(crate) fn size(check: &mut Elaborator<'_>, of: Value) -> Elab<Value> {
    let layout = contents::library_value(check, Role::LayoutOf, &[of])?
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    size_of(check, layout)
}

/// `Valid(T, bytes)`, the goal of a move from bytes to a cell.
pub(crate) fn goal(check: &mut Elaborator<'_>, of: Value, bytes: Value) -> Elab<Value> {
    contents::library_value(check, Role::Valid, &[of, bytes])?
        .ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// `size_of(layout)`.
fn size_of(check: &mut Elaborator<'_>, layout: Value) -> Elab<Value> {
    contents::library_value(check, Role::SizeOf, &[layout])?
        .ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// The bytes read: written out, a content each at its weak head, or
/// `contents(numbers(values))`, read at an index (`language/proofs.md`,
/// The length).
enum Cells {
    Written(Vec<Value>),
    Numbers(Value),
}

/// `values` where the bytes are `contents(numbers(values))`.
fn numbers_of(check: &mut Elaborator<'_>, bytes: Value) -> Elab<Option<Value>> {
    let Some(call) = contents::library_call(check, bytes, &[Role::Contents])? else {
        return Ok(None);
    };
    let [_, list] = call.arguments[..] else {
        return Ok(None);
    };
    Ok(match bytes_call(check, list, Role::Numbers)?.as_deref() {
        Some([values]) => Some(*values),
        _ => None,
    })
}

/// The first `count` contents of a list, each at its weak head; none
/// where the list does not show that many, or shows more.
fn written_cells(check: &mut Elaborator<'_>, bytes: Value, count: u64) -> Elab<Option<Vec<Value>>> {
    let mut cells = Vec::with_capacity(count as usize);
    let mut rest = bytes;
    loop {
        let weak = check.constructor_written(rest)?;
        let (Shape::Rigid(_, Some(fields)), _) = check.shape(weak)? else {
            return Ok(None);
        };
        match fields.count() {
            // `.Nil` at its parameter.
            1 => break,
            3 => {
                if cells.len() as u64 == count {
                    return Ok(None);
                }
                cells.push(check.argument_at(fields, 1)?);
                rest = check.argument_at(fields, 2)?;
            }
            _ => return Ok(None),
        }
    }
    Ok((cells.len() as u64 == count).then_some(cells))
}

/// The value a layout reads from the cells at `start`, of the type
/// `held`; none where a byte does not give it.
fn value_at(
    check: &mut Elaborator<'_>,
    reading: &mut Reading<'_, '_>,
    layout: Value,
    held: Value,
    cells: &Cells,
    start: usize,
) -> Elab<Option<Value>> {
    check.nested(|check| value_here(check, reading, layout, held, cells, start))
}

fn value_here(
    check: &mut Elaborator<'_>,
    reading: &mut Reading<'_, '_>,
    layout: Value,
    held: Value,
    cells: &Cells,
    start: usize,
) -> Elab<Option<Value>> {
    let Some(node) = check.layout_node(layout)? else {
        return Ok(None);
    };
    match node {
        LayoutNode::Scalar { kind, size, .. } => {
            let size_value = size;
            let (Some(kind), Some(size)) = (check.scalar_kind(kind)?, closed_number(check, size)?)
            else {
                return Ok(None);
            };
            let written = match cells {
                Cells::Written(written) => written,
                Cells::Numbers(values) => {
                    let Some(at) = check.natural_like(size_value, &words(start as u64))? else {
                        return Ok(None);
                    };
                    return match kind {
                        ScalarKind::Number { .. } => {
                            numbered_integer(check, reading, held, *values, at, size_value)
                        }
                        ScalarKind::Byte {} => numbered_byte(check, reading, *values, at),
                        _ => Ok(None),
                    };
                }
            };
            let Some(bytes) = written.get(start..start + size as usize) else {
                return Ok(None);
            };
            match kind {
                ScalarKind::Number { .. } => integer(check, reading, held, bytes),
                ScalarKind::Byte {} => match bytes {
                    [content] => contents::initialized_value(check, *content),
                    _ => Ok(None),
                },
                ScalarKind::Address {} => address(check, reading, held, bytes),
                _ => Ok(None),
            }
        }
        LayoutNode::Record { fields, .. } => {
            record(check, reading, held, fields, cells, start, None)
        }
        LayoutNode::Tagged {
            constructors,
            tag,
            start: begin,
            ..
        } => {
            let (Some(tag), Some(begin)) =
                (closed_number(check, tag)?, closed_number(check, begin)?)
            else {
                return Ok(None);
            };
            let Cells::Written(written) = cells else {
                return Ok(None);
            };
            let Some(bytes) = written.get(start..start + tag as usize) else {
                return Ok(None);
            };
            let Some(digits) = closed_bytes(check, bytes)? else {
                return Ok(None);
            };
            let chosen = digits
                .iter()
                .rev()
                .fold(0u64, |number, digit| (number << 8) | u64::from(*digit));
            let Some(chain) = chosen_record(check, constructors, chosen)? else {
                return Ok(None);
            };
            record(
                check,
                reading,
                held,
                chain,
                cells,
                start + begin as usize,
                Some(chosen as usize),
            )
        }
        LayoutNode::Niche {
            constructors,
            held: held_number,
            at: niche,
            width,
            low,
            ..
        } => {
            let (Some(held_number), Some(niche), Some(width), Some(low)) = (
                closed_number(check, held_number)?,
                closed_number(check, niche)?,
                closed_number(check, width)?,
                closed_number(check, low)?,
            ) else {
                return Ok(None);
            };
            // The number of the niche, where its bytes are closed numbers,
            // names a constructor other than the one held; else the bytes
            // are the record of the one held.
            let named = match cells {
                Cells::Written(written) => {
                    let begin = start + niche as usize;
                    match written.get(begin..begin + width as usize) {
                        Some(bytes) => closed_bytes(check, bytes)?,
                        None => return Ok(None),
                    }
                }
                Cells::Numbers(_) => return Ok(None),
            };
            let chosen = match named {
                Some(digits) => {
                    let number = digits
                        .iter()
                        .rev()
                        .fold(0u128, |number, digit| (number << 8) | u128::from(*digit));
                    let Some(other) = number.checked_sub(u128::from(low)) else {
                        return Ok(None);
                    };
                    let Ok(other) = u64::try_from(other) else {
                        return Ok(None);
                    };
                    if other < held_number {
                        other
                    } else {
                        other + 1
                    }
                }
                None => held_number,
            };
            let Some(chain) = chosen_record(check, constructors, chosen)? else {
                return Ok(None);
            };
            record(
                check,
                reading,
                held,
                chain,
                cells,
                start,
                Some(chosen as usize),
            )
        }
        _ => Ok(None),
    }
}

/// The chain of fields of the record of the constructor `chosen` in a
/// chain of choices.
fn chosen_record(check: &mut Elaborator<'_>, chain: Value, chosen: u64) -> Elab<Option<Value>> {
    let mut chain = chain;
    let mut at = 0u64;
    let record = loop {
        match check.layout_node(chain)? {
            Some(LayoutNode::Choice { record, .. }) if at == chosen => break record,
            Some(LayoutNode::Choice { rest, .. }) => {
                chain = rest;
                at += 1;
            }
            Some(LayoutNode::Last { record }) if at == chosen => break record,
            _ => return Ok(None),
        }
    };
    Ok(match check.layout_node(record)? {
        Some(LayoutNode::Record { fields, .. }) => Some(fields),
        _ => None,
    })
}

/// The closed numbers of full bytes `number(n)`.
fn closed_bytes(check: &mut Elaborator<'_>, contents: &[Value]) -> Elab<Option<Vec<u8>>> {
    let mut digits = Vec::with_capacity(contents.len());
    for content in contents {
        let Some(byte) = contents::initialized_value(check, *content)? else {
            return Ok(None);
        };
        let Some(digit) = number_of_byte(check, byte)? else {
            return Ok(None);
        };
        digits.push(digit);
    }
    Ok(Some(digits))
}

/// The closed `n` of a byte `number(n)`.
fn number_of_byte(check: &mut Elaborator<'_>, byte: Value) -> Elab<Option<u8>> {
    let Some(call) = bytes_call(check, byte, Role::Number)? else {
        return Ok(None);
    };
    let [n] = call[..] else {
        return Ok(None);
    };
    Ok(closed_number(check, n)?.and_then(|n| u8::try_from(n).ok()))
}

/// The arguments of a call of the member of a role, as it stands: a
/// declared member called is rigid, a definition waits. Unlike
/// `contents::library_call`, it reads through no binding.
pub(crate) fn bytes_call(
    check: &mut Elaborator<'_>,
    value: Value,
    name: Role,
) -> Elab<Option<Vec<Value>>> {
    let Some((block, member)) = check.elaboration.role(name) else {
        return Ok(None);
    };
    // A declared member called is rigid, a definition waits.
    let forced = check.force(value)?;
    let (called, named, arguments) = match (forced, check.shape(forced)?) {
        (_, (Shape::Rigid(mentioned, Some(arguments)), _)) => {
            (mentioned.block, mentioned.member, arguments)
        }
        (Value::Neutral(neutral), _) => match crate::equality::called(check, neutral) {
            Some(call) => call,
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    if named != member || !called.is_some_and(|called| std::sync::Arc::ptr_eq(called, block)) {
        return Ok(None);
    }
    let mut values = Vec::with_capacity(arguments.count());
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    Ok(Some(values))
}

/// An integer of the type `held` from bytes `number(n)`, the lowest
/// first: `from_numbers` of the `n`, read by `numbers_read_as_integer`.
fn integer(
    check: &mut Elaborator<'_>,
    reading: &mut Reading<'_, '_>,
    held: Value,
    contents: &[Value],
) -> Elab<Option<Value>> {
    let mut numbers = Vec::with_capacity(contents.len());
    for content in contents {
        let Some(byte) = contents::initialized_value(check, *content)? else {
            return Ok(None);
        };
        let Some(call) = bytes_call(check, byte, Role::Number)? else {
            return Ok(None);
        };
        let [n] = call[..] else {
            return Ok(None);
        };
        numbers.push(n);
    }
    let weak = check.weak_head(held)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if arguments.count() != 2 {
        return Ok(None);
    }
    let (sign, width) = (
        check.argument_at(arguments, 0)?,
        check.argument_at(arguments, 1)?,
    );
    let Some(from_numbers) = bytes_member(check, Role::FromNumbers) else {
        return Ok(None);
    };
    // The numbers are of the type `from_numbers` reads a list of.
    let (from_numbers_member, declared) =
        crate::unify::applied(check, luminus_kernel::Callee::Member(from_numbers), &[])?;
    let mut telescope = check
        .telescope(declared)
        .map_err(crate::elaboration::Stop::from)?;
    crate::unify::give_fitted(check, &mut telescope, sign)?;
    crate::unify::give_fitted(check, &mut telescope, width)?;
    let list = check.parameter(&telescope)?;
    let Some(word) = pointed_type(check, list)? else {
        return Ok(None);
    };
    let Some(values) = list_value(check, word, &numbers)? else {
        return Ok(None);
    };
    let value = crate::unify::applied(
        check,
        luminus_kernel::Callee::Value(from_numbers_member),
        &[sign, width, values],
    )?
    .0;
    if !hint(
        check,
        reading,
        Role::NumbersReadAsInteger,
        &[sign, width, values],
    )? {
        return Ok(None);
    }
    Ok(Some(value))
}

/// The words of a number, the lowest first.
fn words(number: u64) -> Vec<u32> {
    let mut words = vec![number as u32, (number >> 32) as u32];
    while words.last() == Some(&0) {
        words.pop();
    }
    words
}

/// An integer of the type `held` from the numbers `values` at `at`:
/// `from_numbers` of the `size` of them there, read by
/// `numbers_at_read_as_integer`.
fn numbered_integer(
    check: &mut Elaborator<'_>,
    reading: &mut Reading<'_, '_>,
    held: Value,
    values: Value,
    at: Value,
    size: Value,
) -> Elab<Option<Value>> {
    let weak = check.weak_head(held)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if arguments.count() != 2 {
        return Ok(None);
    }
    let (sign, width) = (
        check.argument_at(arguments, 0)?,
        check.argument_at(arguments, 1)?,
    );
    let Some(word) = check
        .type_of_waiting(values)?
        .map(|list| pointed_type(check, list))
    else {
        return Ok(None);
    };
    let Some(word) = word? else {
        return Ok(None);
    };
    let (Some(dropped), Some(from_numbers)) = (
        contents::library_value(check, Role::Drop, &[word, at, values])?,
        bytes_member(check, Role::FromNumbers),
    ) else {
        return Ok(None);
    };
    let Some(window) = contents::library_value(check, Role::Take, &[word, size, dropped])? else {
        return Ok(None);
    };
    let (from_numbers, _) =
        crate::unify::applied(check, luminus_kernel::Callee::Member(from_numbers), &[])?;
    let value = crate::unify::applied(
        check,
        luminus_kernel::Callee::Value(from_numbers),
        &[sign, width, window],
    )?
    .0;
    if !hint(
        check,
        reading,
        Role::NumbersAtReadAsInteger,
        &[sign, width, values, at],
    )? {
        return Ok(None);
    }
    Ok(Some(value))
}

/// A byte from the numbers `values` at `at`: `number_at`, read by
/// `number_at_reads_as_byte`.
fn numbered_byte(
    check: &mut Elaborator<'_>,
    reading: &mut Reading<'_, '_>,
    values: Value,
    at: Value,
) -> Elab<Option<Value>> {
    let Some(number_at) = bytes_member(check, Role::NumberAt) else {
        return Ok(None);
    };
    let value = crate::unify::applied(
        check,
        luminus_kernel::Callee::Member(number_at),
        &[values, at],
    )?
    .0;
    if !hint(check, reading, Role::NumberAtReadsAsByte, &[values, at])? {
        return Ok(None);
    }
    Ok(Some(value))
}

/// An address of the type `held`, `Pointer(T)`, from the eight pieces of
/// one address `of`, in order: `address_as(of, T = T)`.
fn address(
    check: &mut Elaborator<'_>,
    reading: &mut Reading<'_, '_>,
    held: Value,
    contents: &[Value],
) -> Elab<Option<Value>> {
    let mut of = None;
    for (place, content) in contents.iter().enumerate() {
        let Some(byte) = contents::initialized_value(check, *content)? else {
            return Ok(None);
        };
        let Some(call) = bytes_call(check, byte, Role::Piece)? else {
            return Ok(None);
        };
        let [pointed, address, k] = call[..] else {
            return Ok(None);
        };
        if closed_number(check, k)? != Some(place as u64) {
            return Ok(None);
        }
        match of {
            None => of = Some((pointed, address)),
            Some((_, first)) => {
                if !check.converts_as_it_stands(first, address)? {
                    return Ok(None);
                }
            }
        }
    }
    let Some((pointed, of)) = of else {
        return Ok(None);
    };
    let Some(target) = pointed_type(check, held)? else {
        return Ok(None);
    };
    let Some(address_as) = bytes_member(check, Role::AddressAs) else {
        return Ok(None);
    };
    let value = crate::unify::applied(
        check,
        luminus_kernel::Callee::Member(address_as),
        &[pointed, target, of],
    )?
    .0;
    if !hint(
        check,
        reading,
        Role::PiecesOfRetypedAddressAreSame,
        &[pointed, target, of],
    )? {
        return Ok(None);
    }
    // An address in hand is bounded (`held_bounded`).
    if let Value::Local(local) = check.force(of)?
        && matches!(check.in_hand(local), Ok(true))
        && let Some(lemma) = bytes_member(check, Role::HeldBounded)
    {
        let of_type = check.local_type(local);
        let held =
            crate::unify::applied(check, luminus_kernel::Callee::Member(lemma), &[of_type, of])?;
        reading.hints.push(held);
    }
    // Its bound: kept where the address is no larger, asked otherwise.
    let first = [pointed, target, of];
    if !hint(
        check,
        reading,
        Role::RetypedSmallerAddressKeepsBound,
        &first,
    )? {
        hint(check, reading, Role::RetypedAddressIsBounded, &first)?;
    }
    Ok(Some(value))
}

/// `T` of a former of one argument at it, as `Pointer(T)` or `List(T)`.
fn pointed_type(check: &mut Elaborator<'_>, held: Value) -> Elab<Option<Value>> {
    let weak = check.weak_head(held)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if arguments.count() != 1 {
        return Ok(None);
    }
    Ok(Some(check.argument_at(arguments, 0)?))
}

/// `T` and `n` of an `Array(T, n)`.
fn array_parts(check: &mut Elaborator<'_>, held: Value) -> Elab<Option<(Value, Value)>> {
    Ok(crate::arrays::array_type(check, held)?.map(|array| (array.held, array.length)))
}

/// A list of these values, of the type `held`.
fn list_value(check: &mut Elaborator<'_>, held: Value, items: &[Value]) -> Elab<Option<Value>> {
    let Some((list_block, list)) = check.elaboration.role(Role::List) else {
        return Ok(None);
    };
    let constructors = check
        .elaboration
        .constructors(Some(list_block), list)
        .map(|constructors| {
            constructors
                .iter()
                .map(|constructor| constructor.member)
                .collect::<Vec<_>>()
        });
    let Some([nil, prepend]) = constructors
        .as_deref()
        .map(|found| [found.first(), found.get(1)])
    else {
        return Ok(None);
    };
    let (Some(nil), Some(prepend)) = (nil.copied(), prepend.copied()) else {
        return Ok(None);
    };
    let nil = check.writer_mut().import(list_block, nil);
    let prepend = check.writer_mut().import(list_block, prepend);
    let mut list = crate::unify::applied(check, luminus_kernel::Callee::Member(nil), &[held])?.0;
    for item in items.iter().rev() {
        list = crate::unify::applied(
            check,
            luminus_kernel::Callee::Member(prepend),
            &[held, *item, list],
        )?
        .0;
    }
    Ok(Some(list))
}

/// The cells `.Initialized` of each value, a list of `Content(T)`.
fn initialized_cells(
    check: &mut Elaborator<'_>,
    held: Value,
    items: &[Value],
) -> Elab<Option<Value>> {
    let (Some((content_block, content)), Some((list_block, list))) = (
        check.elaboration.role(Role::Content),
        check.elaboration.role(Role::List),
    ) else {
        return Ok(None);
    };
    let constructor = |check: &mut Elaborator<'_>, block, former, number: usize| {
        check
            .elaboration
            .constructors(Some(block), former)
            .and_then(|constructors| constructors.get(number))
            .map(|constructor| constructor.member)
    };
    let (Some(initialized), Some(nil), Some(prepend)) = (
        constructor(check, content_block, content, 1),
        constructor(check, list_block, list, 0),
        constructor(check, list_block, list, 1),
    ) else {
        return Ok(None);
    };
    let initialized = check.writer_mut().import(content_block, initialized);
    let nil = check.writer_mut().import(list_block, nil);
    let prepend = check.writer_mut().import(list_block, prepend);
    let content_former = check.writer_mut().import(content_block, content);
    let cell_type = crate::unify::applied(
        check,
        luminus_kernel::Callee::Member(content_former),
        &[held],
    )?
    .0;
    let mut list =
        crate::unify::applied(check, luminus_kernel::Callee::Member(nil), &[cell_type])?.0;
    for item in items.iter().rev() {
        let cell = crate::unify::applied(
            check,
            luminus_kernel::Callee::Member(initialized),
            &[held, *item],
        )?
        .0;
        list = crate::unify::applied(
            check,
            luminus_kernel::Callee::Member(prepend),
            &[cell_type, cell, list],
        )?
        .0;
    }
    Ok(Some(list))
}

/// A record read from the cells, along the links of its layout: the
/// constructor `chosen` of the type, or its one constructor or tuple.
fn record(
    check: &mut Elaborator<'_>,
    reading: &mut Reading<'_, '_>,
    held: Value,
    chain: Value,
    cells: &Cells,
    start: usize,
    chosen: Option<usize>,
) -> Elab<Option<Value>> {
    // The types of the fields, from the constructor or the tuple type.
    let weak = check.weak_head(held)?;
    let (target, mut telescope, parameters) = match check.shape(weak)? {
        (Shape::TupleType, _) => (
            None,
            check.open(weak).map_err(crate::elaboration::Stop::from)?,
            Vec::new(),
        ),
        (Shape::Rigid(former, arguments), _) => {
            let Some(constructors) = check.elaboration.constructors(former.block, former.member)
            else {
                return Ok(None);
            };
            let Some(constructor) = constructors.get(chosen.unwrap_or(0)).map(|c| c.member) else {
                return Ok(None);
            };
            let target = match former.block {
                Some(block) => check.writer_mut().import(block, constructor),
                None => Target::Own(constructor),
            };
            let mut parameters = Vec::new();
            if let Some(arguments) = arguments {
                for position in 0..arguments.count() {
                    parameters.push(check.argument_at(arguments, position)?);
                }
            }
            let (member, declared) =
                crate::unify::applied(check, luminus_kernel::Callee::Member(target), &[])?;
            let mut telescope = check
                .telescope(declared)
                .map_err(crate::elaboration::Stop::from)?;
            for parameter in &parameters {
                crate::unify::give_fitted(check, &mut telescope, *parameter)?;
            }
            (Some(member), telescope, parameters)
        }
        _ => return Ok(None),
    };
    let mut fields = Vec::new();
    let mut chain = chain;
    loop {
        match check.layout_node(chain)? {
            Some(LayoutNode::End {}) => break,
            Some(LayoutNode::Field {
                offset,
                layout,
                rest,
            }) => {
                let Some(offset) = closed_number(check, offset)? else {
                    return Ok(None);
                };
                let field_type = check.parameter(&telescope)?;
                let start = start + offset as usize;
                let Some(value) = value_at(check, reading, layout, field_type, cells, start)?
                else {
                    return Ok(None);
                };
                crate::unify::give_fitted(check, &mut telescope, value)?;
                fields.push(value);
                chain = rest;
            }
            // `whole` refuses an erased field.
            _ => return Ok(None),
        }
    }
    Ok(Some(match target {
        Some(member) => {
            let mut given = parameters;
            given.extend(fields);
            crate::unify::applied(check, luminus_kernel::Callee::Value(member), &given)?.0
        }
        None => crate::unify::tuple_at(check, weak, &fields)?,
    }))
}
