//! `Valid(T, bytes)`: that a list of contents of `Byte` is a value of
//! `T` (`language/proofs.md`, `Valid`); `Kept`, and `Bounded`.
//!
//! **The walk.** A hole of `Valid` is read by one walk over the layout of
//! `T` (`LayoutNode`, the one decoder, `layout_node.rs`): each node reads
//! the value from the bytes at its place. A scalar is read from the bytes
//! that lie there: an integer is `from_numbers` of their numbers, a
//! `Byte` the byte, an address `address_as(of, T = T)` of the address
//! whose eight pieces are there in order; a record is its constructor or
//! its tuple of the values of its fields; a type with a tag is the record
//! of the constructor its tag names, the tag read a byte at a time from
//! the lowest; at the niche shape, the record of the constructor its
//! niche names, else of the one held; an array is its cells, seen as the
//! array by `cells_as_array`. A layout nobody has written is a tree of
//! these nodes, read at any depth.
//!
//! **The bytes** are read as they are written: the contents written out,
//! each at its weak head, and after them at most one stretch
//! `contents(numbers(values))` that ends the list (`language/proofs.md`,
//! The length). A scalar's bytes lie in the part written, in the stretch,
//! or across the two: an integer's numbers are those written then
//! `take(k, drop(j, values))`, a `Byte` of the stretch is
//! `nth(numbers(values), j)` of a part that `j` is below their length.
//!
//! **A tag that is a number of the scope.** A byte of the tag that is
//! `number(n = t)` with `t` no closed number takes the digit the facts in
//! scope fix: of the digits the constructors left by the bytes below have
//! there, the first `t == d` the driver proves, a part whose proof is a
//! hypothesis of the fields, `d` made by the rule of a number at the type
//! of `t` (`number_of`), as a literal is, whoever wrote the type. Where none
//! is proved, the hole fails naming the split of the first `t == d` not
//! decided on the path (`Split::Equality`), so that the stage of cases
//! asks again under each decision (`cases.rs`); past the last digit no
//! constructor is named, and the contradiction of the driver refutes the
//! branch, as `language/proofs.md` states the proof: a `match` on `t == i`
//! for each constructor `i`.
//!
//! **The proof.** The value read is given to the constructor of `Valid`,
//! and each field after it is a part of the goal (`Goal::named_part`),
//! asked of the driver: `whole` and `read` compute, `long` is decided
//! arithmetic, `filled` and `bounded` have their deciders. Where the
//! bytes are those of a value at its own type, the rule of a goal of
//! `bytes.lus` proves the hole (`valid_bytes_of_value`), which the driver
//! asks where this decider does not. The reading of a scalar's bytes is
//! by the rules of computation of the library, which decided equality
//! reads: no lemma is named here, and the rules check the term as any
//! term.
//!
//! **`Kept`** is `.Alone` where the type is whole and the part is 1, and
//! otherwise `.Exact` at `from_bytes` of a proof of `Valid` of the bytes,
//! each a part, `same` decided equality with the rule that the bytes of
//! a valid value whose free bytes are empty are its bytes.
//!
//! **`Bounded`.** A value in hand by `held_bounded`, which the rules
//! take of a value in hand alone (`Known::Held`); otherwise the goal it
//! computes to, with the bound of each value in hand it reads a
//! hypothesis, so that an address read at another type is bounded by
//! decided arithmetic (`language/proofs.md`, The bound of an address).
//!
//! LUS3005 where the hole fails, naming what failed.
//!
//! Time: the walk is O(the nodes of the layout read and the bytes
//! written), each node a weak head, and each field of a record given
//! once to its binder (`RecordFields`); each field a part, whose cost is
//! that of its goal; a tag read from the scope asks at most the digits of
//! the constructors at each of its bytes. The proof of `read` over an
//! array of many cells is a tuple a cell deep, which the rules type
//! nesting once a cell: its stack bounds it, and refuses past that bound.
//!
//! tidy(scope valid_roles): the deciders of `Valid`, `Kept` and `Bounded`

use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::Reads;
use luminus_rules::TypingReads;
use luminus_rules::enumerations::{ContentForm, KeptForm, ListForm};
use luminus_rules::terms::{ConstructorNumber, Target};
use luminus_rules::{LayoutNode, LiteralShape, ProofStep, ScalarKind, Shape, Value};

use luminus_diagnostics::{Code, Message, Value as Named};

use crate::answer::{Answer, Failure, Proof, Said};
use crate::contents;
use crate::goal::{Goal, Split};
use crate::view::Searching;
use luminus_checker_state::checker::{Answered as _, Reading as _, Stopping};
use luminus_checker_state::roles::{NotPlayed, Played};
use luminus_names::role_table::Role;

/// The decider of `Valid(T, bytes)` (`table.rs`).
pub(crate) fn valid(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some((constructor, held, bytes)) = asked(&mut check.asking(), goal.type_())? else {
        return Ok(Answer::NotMine);
    };
    for part in [held, bytes] {
        if let Some(on) = check.checker.rules.converting().waits_on(part)? {
            return Ok(Answer::Waits(on));
        }
    }
    // The bytes of a value at its own type are the rule's
    // (`valid_bytes_of_value`), at that value.
    if own_bytes(&mut check.asking(), held, bytes)? {
        return Ok(fails("Valid", NOT_READ));
    }
    let mut steps = Vec::new();
    Ok(
        match valid_value(check, goal, constructor, (held, bytes), &mut steps)? {
            Ok(proof) => proved(steps, proof),
            Err(unread) => unread.answer("Valid"),
        },
    )
}

/// Whether the bytes are `to_bytes(item)` at a type that converts with
/// `T`, at their weak head: `content_bytes(.Initialized(item))`, as the
/// move to the bytes of a cell writes them, is `to_bytes(item)` there,
/// which unfolds only where it is closed.
fn own_bytes(check: &mut Asking<'_, '_>, held: Value, bytes: Value) -> Stopping<bool> {
    let bytes = check.checker.rules.converting().weak_head(bytes)?;
    let Some(call) = luminus_checker_asking::library::library_call(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        bytes,
        &[Role::ToBytes],
    )?
    else {
        return Ok(false);
    };
    let [of, _] = call[..] else {
        return Ok(false);
    };
    check.converts_where_it_stands(of, held)
}

/// Why a hole is not proved: a reason, and the splits that may prove it.
enum Unread {
    Because(&'static str),
    /// A role the proof needs that the run does not play: LUS1004 at the
    /// hole (`language/library.md`, Roles).
    NotPlayed(NotPlayed),
    /// What a part answered: a wait, or a failure, said as the hole's.
    Part(Answer, &'static str),
    /// The splits of a tag of the scope (`Split::Equality`).
    Splits(Vec<Split>),
}

impl Unread {
    fn answer(self, asked: &str) -> Answer {
        match self {
            Self::Because(reason) => fails(asked, reason),
            Self::NotPlayed(not_played) => Answer::Fails(Failure::refuted(
                NotPlayed::CODE,
                NotPlayed::SECTION,
                not_played.message(&format!("a proof of `{asked}`")),
            )),
            Self::Splits(splits) => Answer::Fails(Failure::refuted_by(
                Code::ValidFails,
                "proofs.md#valid",
                Said::Made(said(asked, NOT_READ), String::new()),
                Vec::new(),
                splits,
            )),
            Self::Part(answer, reason) => match answer {
                Answer::Waits(on) => Answer::Waits(on),
                Answer::Fails(stopped @ Failure::Stopped(_)) => Answer::Fails(stopped),
                Answer::Fails(Failure::Refuted(part)) => match fails(asked, reason) {
                    Answer::Fails(said) => Answer::Fails(part.restated(said)),
                    other @ (Answer::Proved(_) | Answer::NotMine | Answer::Waits(_)) => other,
                },
                Answer::Proved(_) | Answer::NotMine => fails(asked, reason),
            },
        }
    }
}

/// What reading gives: a value or a proof, or why not.
type Read = Result<Value, Unread>;

/// LUS3005: a hole of `Valid` or `Kept` fails, for this reason.
fn fails(asked: &str, reason: &str) -> Answer {
    Answer::Fails(Failure::refuted(
        Code::ValidFails,
        "proofs.md#valid",
        said(asked, reason),
    ))
}

/// What LUS3005 says.
fn said(asked: &str, reason: &str) -> Message {
    Message::new("`{asked}` fails: {reason}")
        .with("asked", Named::Text(asked.to_owned()))
        .with("reason", Named::Text(reason.to_owned()))
}

/// A proof of its steps and a value.
fn proved(steps: Vec<ProofStep>, value: Value) -> Answer {
    Answer::Proved(Proof {
        steps,
        result: luminus_rules::ProofPart::Value(value),
    })
}

const NOT_WHOLE: &str = "no bytes are a value of this type: its layout is not known, or not whole";
const NOT_FILLED: &str = "the value is not shown filled";
const NOT_BOUNDED: &str = "an address in the value is not shown bounded";
const NOT_READ: &str = "the bytes are not read as a value of this type";
const NOT_LONG: &str = "the length of the bytes is not shown to be the size of the type";
const KEPT_PADS: &str = "below part 1 the bytes are to be those of the value exactly, and a byte the layout leaves free is not shown empty";

/// The constructor of `Valid`, `T` and the bytes a hole asks.
type Asked = (Target, Value, Value);

/// The constructor of `Valid`, `T` and the bytes, where the type is
/// `Valid(T, bytes)`.
fn asked(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<Asked>> {
    let Some(call) = luminus_checker_asking::library::library_call(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
        &[Role::Valid],
    )?
    else {
        let weak = check.checker.rules.converting().weak_head(type_)?;
        return asked_rigid(check, weak);
    };
    let [held, bytes] = call[..] else {
        return Ok(None);
    };
    // The call matched is of the member that plays `Valid`.
    let valid = check.checker.members.proved(Role::Valid, Role::Valid)?;
    Ok(only_constructor(check.checker, valid).map(|constructor| (constructor, held, bytes)))
}

/// `Valid(T, bytes)` as a former applied, at its weak head.
fn asked_rigid(check: &mut Asking<'_, '_>, weak: Value) -> Stopping<Option<Asked>> {
    let Some(valid) = check.checker.members.offered(Role::Valid) else {
        return Ok(None);
    };
    let Some((asked, Some(arguments))) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        weak,
    )?
    else {
        return Ok(None);
    };
    if !valid.is(asked.block, asked.member) || arguments.count() != 2 {
        return Ok(None);
    }
    let held = check.checker.rules.converting().argument_at(arguments, 0)?;
    let bytes = check.checker.rules.converting().argument_at(arguments, 1)?;
    Ok(only_constructor(check.checker, valid).map(|constructor| (constructor, held, bytes)))
}

/// The one constructor of the `type` that plays a role, as a target; none
/// where it has another.
fn only_constructor<'s>(check: &mut Checker<'s>, played: Played<'s>) -> Option<Target> {
    let [only] = played.constructors(&check.members)? else {
        return None;
    };
    let member = only.member;
    Some(played.of_its_block(check, member))
}

/// The constructor at `place` of the `type` that plays a role, offered:
/// none where the run plays none, and the reader finds no proof by it.
fn constructor_at(
    check: &mut Checker<'_>,
    name: Role,
    number: luminus_rules::terms::ConstructorNumber,
) -> Option<Target> {
    let played = check.members.offered(name)?;
    let member = played
        .constructors(&check.members)
        .and_then(|constructors| number.item(constructors))?
        .member;
    Some(played.of_its_block(check, member))
}

/// A proof of `Valid(T, bytes)`: the value read off the bytes, given to
/// the constructor, each field after it a part.
fn valid_value(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    constructor: Target,
    (held, bytes): (Value, Value),
    steps: &mut Vec<ProofStep>,
) -> Stopping<Read> {
    let Some(layout) = layout_of(&mut check.asking(), held)? else {
        return Ok(Err(Unread::Because(NOT_WHOLE)));
    };
    if closed_size(&mut check.asking(), held)?.is_none() {
        return Ok(Err(Unread::Because(NOT_WHOLE)));
    }
    let laid = Bytes::of(&mut check.asking(), bytes)?;
    // The bytes as they were read, which convert with those asked: each
    // field reads the contents written out, not a call that opens to them.
    let list = bytes_type(check, constructor, held)?;
    let Some(read) = laid.as_read(check, list)? else {
        return Ok(Err(Unread::Because(NOT_READ)));
    };
    let mut reading = Reading {
        goal,
        steps,
        bytes: &laid,
        read,
        words: Vec::new(),
        natural: match check.checker.needed_by_proof(Role::Natural) {
            Ok(natural) => {
                luminus_checker_asking::library::applied(&mut check.asking(), natural, &[])?
            }
            Err(not_played) => return Ok(Err(Unread::NotPlayed(not_played))),
        },
    };
    let value = match value_at(check, &mut reading, layout, held, 0)? {
        Ok(value) => value,
        Err(unread) => return Ok(Err(unread)),
    };
    let words = reading.words;
    fields_proved(
        check,
        goal,
        steps,
        constructor,
        &[held, read, value],
        &words,
    )
}

/// The type of the bytes, `List(Content(Byte))`, as `Valid` declares its
/// binder: read off its constructor at `T`, not off the value, which a
/// search may hand over as a call whose type is not on its head.
fn bytes_type(check: &mut Searching<'_, '_>, constructor: Target, held: Value) -> Stopping<Value> {
    let (_, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(constructor),
        &[],
    )?;
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(declared)
        .map_err(luminus_checker_state::checker::Stop::from)?;
    luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, held)?;
    Ok(check.checker.rules.converting().parameter(&telescope)?)
}

/// A member called at the values given first and at a proof of each
/// binder after them, each a part of the goal.
fn fields_proved(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    steps: &mut Vec<ProofStep>,
    target: Target,
    first: &[Value],
    more: &[(Value, Value)],
) -> Stopping<Read> {
    let (_, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[],
    )?;
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(declared)
        .map_err(luminus_checker_state::checker::Stop::from)?;
    let mut given = first.to_vec();
    for value in first {
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, *value)?;
    }
    while telescope.given() < telescope.count() {
        let part = check.checker.rules.converting().parameter(&telescope)?;
        let field = given.len() - first.len();
        let proof = match goal.named_part(check, part, more, steps)? {
            Ok(proof) => proof,
            Err(answer) => return Ok(Err(Unread::Part(answer, reason(field)))),
        };
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, proof)?;
        given.push(proof);
    }
    // The member called by its mention: a definition stays its call, as
    // the source writes it, and is opened where a rule reads it.
    Ok(Ok(luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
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
        2 => NOT_FILLED,
        3 => NOT_BOUNDED,
        _ => NOT_READ,
    }
}

/// A hole of `Kept(T, bytes, part)` (`language/proofs.md`, `Kept`):
/// `.Alone` where the type is whole and the part is 1, and otherwise
/// `.Exact` at `from_bytes` of a proof of `Valid` of the bytes, each
/// field a part. LUS3005 where none holds.
pub(crate) fn kept(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(call) = luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        goal.type_(),
        &[Role::Kept],
    )?
    else {
        return kept_rigid(check, goal);
    };
    let [held, bytes, part] = call[..] else {
        return Ok(Answer::NotMine);
    };
    kept_of(check, goal, [held, bytes, part])
}

/// `Kept(T, bytes, part)` as a former applied, at its weak head.
fn kept_rigid(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(kept) = check.checker.members.offered(Role::Kept) else {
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
    if !kept.is(asked.block, asked.member) || arguments.count() != 3 {
        return Ok(Answer::NotMine);
    }
    let given = [
        check.checker.rules.converting().argument_at(arguments, 0)?,
        check.checker.rules.converting().argument_at(arguments, 1)?,
        check.checker.rules.converting().argument_at(arguments, 2)?,
    ];
    kept_of(check, goal, given)
}

fn kept_of(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    [held, bytes, part]: [Value; 3],
) -> Stopping<Answer> {
    for value in [held, bytes, part] {
        if let Some(on) = check.checker.rules.converting().waits_on(value)? {
            return Ok(Answer::Waits(on));
        }
    }
    let (Some(alone), Some(exact)) = (
        constructor_at(check.checker, Role::Kept, KeptForm::Alone.number()),
        constructor_at(check.checker, Role::Kept, KeptForm::Exact.number()),
    ) else {
        return Ok(Answer::NotMine);
    };
    // `.Alone`, where the part converts to 1 and the type is whole.
    let mut steps = Vec::new();
    if let Some(proof) = alone_proved(check, goal, &mut steps, alone, &[held, bytes, part])? {
        return Ok(proved(steps, proof));
    }
    // `.Exact`, at the value a proof of `Valid` of the bytes reads.
    let mut steps = Vec::new();
    let valid = match check.checker.needed_by_proof(Role::Valid) {
        Ok(valid) => valid,
        Err(not_played) => return Ok(Unread::NotPlayed(not_played).answer("Kept")),
    };
    let asked =
        luminus_checker_asking::library::applied(&mut check.asking(), valid, &[held, bytes])?;
    // The proof as it was built, not a local that names it: its value is
    // the one read.
    let valid = match goal.part(check, asked, &[])? {
        Answer::Proved(proof) => match proof.placed(&mut steps) {
            luminus_rules::ProofPart::Value(valid) => valid,
            luminus_rules::ProofPart::Step(_)
            | luminus_rules::ProofPart::Apply(..)
            | luminus_rules::ProofPart::Field(..)
            | luminus_rules::ProofPart::Function { .. }
            | luminus_rules::ProofPart::FunctionType { .. }
            | luminus_rules::ProofPart::Tuple(_)
            | luminus_rules::ProofPart::TupleType { .. }
            | luminus_rules::ProofPart::NoBranch { .. }
            | luminus_rules::ProofPart::Decided(_)
            | luminus_rules::ProofPart::Cast { .. }
            | luminus_rules::ProofPart::Sequence { .. }
            | luminus_rules::ProofPart::Cases { .. } => return Ok(fails("Kept", NOT_READ)),
        },
        other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
            return Ok(Unread::Part(other, NOT_READ).answer("Kept"));
        }
    };
    let value = check.checker.rules.field_of(valid, 0)?;
    Ok(
        match fields_proved(
            check,
            goal,
            &mut steps,
            exact,
            &[held, bytes, part, value],
            &[],
        )? {
            Ok(proof) => proved(steps, proof),
            Err(Unread::Part(answer, _)) => Unread::Part(answer, KEPT_PADS).answer("Kept"),
            Err(unread) => unread.answer("Kept"),
        },
    )
}

/// `.Alone` at the values given first: `whole` a part, and `alone`
/// where its sides convert; none otherwise.
// tidy(drops_error): one way of the decider of `Kept` among two: a part not proved here, failing or
// waiting, gives way to `.Exact`
fn alone_proved(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    steps: &mut Vec<ProofStep>,
    constructor: Target,
    first: &[Value],
) -> Stopping<Option<Value>> {
    let (member, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(constructor),
        &[],
    )?;
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(declared)
        .map_err(luminus_checker_state::checker::Stop::from)?;
    for value in first {
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, *value)?;
    }
    let whole_goal = check.checker.rules.converting().parameter(&telescope)?;
    let Ok(whole) = goal.named_part(check, whole_goal, &[], steps)? else {
        return Ok(None);
    };
    luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, whole)?;
    // `alone` by conversion alone: a variable part is below 1.
    let alone_goal = check.checker.rules.converting().parameter(&telescope)?;
    let Some([of, left, right]) = check.checker.rules.converting().equal_sides(alone_goal)? else {
        return Ok(None);
    };
    if !check.asking().converts_where_it_stands(left, right)? {
        return Ok(None);
    }
    let Some((alone, _)) = contents::reflexive(&mut check.asking(), of, left, right)? else {
        return Ok(None);
    };
    let mut given = first.to_vec();
    given.extend([whole, alone]);
    Ok(Some(
        luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Value(member),
            &given,
        )?
        .0,
    ))
}

/// The decider of `Bounded(value)` (`table.rs`): a fact; a value in
/// hand by `held_bounded`; otherwise the goal it computes to, with the
/// bound of each value in hand it reads a hypothesis.
pub(crate) fn bounded(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(call) = luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        goal.type_(),
        &[Role::Bounded],
    )?
    else {
        return Ok(Answer::NotMine);
    };
    let [held, value] = call[..] else {
        return Ok(Answer::NotMine);
    };
    for part in [held, value] {
        if let Some(on) = check.checker.rules.converting().waits_on(part)? {
            return Ok(Answer::Waits(on));
        }
    }
    let asked = goal.type_();
    if let Some(fact) = goal.hypothesis_of(check, asked)? {
        return Ok(proved(Vec::new(), fact));
    }
    if let Some(proof) = held_bounded(&mut check.asking(), held, value, asked)? {
        return Ok(proved(Vec::new(), proof));
    }
    // What `Bounded` computes to: a goal of another head, or none.
    let opened = check.checker.rules.converting().weak_head(asked)?;
    if luminus_checker_asking::library::library_call(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        opened,
        &[Role::Bounded],
    )?
    .is_some()
    {
        return not_bounded(check.checker, Answer::NotMine, (held, value));
    }
    let mut hypotheses = Vec::new();
    for (local, type_) in in_hand_read(&mut check.asking(), value)? {
        if let Some((proof, bound)) = contents::lemma(
            &mut check.asking(),
            Role::HeldBounded,
            &[type_, Value::Local(local)],
        )? {
            hypotheses.push((proof, bound));
        }
    }
    match goal.part(check, opened, &hypotheses)? {
        Answer::Proved(proof) => Ok(Answer::Proved(proof)),
        answer @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
            not_bounded(check.checker, answer, (held, value))
        }
    }
}

/// LUS3005 of `Bounded(value)`, naming the value and its type
/// (`language/proofs.md`, The bound of an address), with what the part
/// that was asked read; its wait, or a budget it passed, as it is.
fn not_bounded(
    check: &mut Checker<'_>,
    answer: Answer,
    (type_, value): (Value, Value),
) -> Stopping<Answer> {
    let said = Message::new(
        "`Bounded` fails: the addresses of `{value}`, of type `{type}`, are not shown bounded",
    )
    .with(
        "value",
        Named::Text(luminus_checker_report::printer::printed(check, value)),
    )
    .with(
        "type",
        Named::Text(luminus_checker_report::printer::printed(check, type_)),
    );
    let refused = Failure::refuted(Code::ValidFails, "proofs.md#valid", said);
    Ok(match answer {
        Answer::Waits(on) => Answer::Waits(on),
        Answer::Fails(stopped @ Failure::Stopped(_)) => Answer::Fails(stopped),
        Answer::Fails(Failure::Refuted(part)) => Answer::Fails(part.restated(refused)),
        Answer::Proved(_) | Answer::NotMine => Answer::Fails(refused),
    })
}

/// `held_bounded` of a value the program has in hand, where `Bounded` of
/// it at `type_` is `asked`.
fn held_bounded(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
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
    let Some((proof, bounded)) =
        contents::lemma(&mut check.asking(), Role::HeldBounded, &[type_, value])?
    else {
        return Ok(None);
    };
    Ok(check
        .asking()
        .converts_where_it_stands(bounded, asked)?
        .then_some(proof))
}

/// The locals in hand a value reads through the arguments of its calls,
/// its constructors and its tuples, each with its type, once each. Each
/// value is read once, so a value that shares a part is read in O(its
/// distinct nodes), in a loop.
// tidy(decides roles_called): the arguments of a call a value reads, for the locals in hand among
// them: no goal
// tidy(ends): each value once, by `seen`
fn in_hand_read(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    value: Value,
) -> Stopping<Vec<(luminus_rules::Local, Value)>> {
    let mut found: Vec<(luminus_rules::Local, Value)> = Vec::new();
    let mut work = vec![value];
    let mut seen: luminus_structures::Set<Value> = luminus_structures::Set::default();
    while let Some(value) = work.pop() {
        let value = check.checker.rules.converting().force(value)?;
        if !seen.insert(value) {
            continue;
        }
        match value.blocking() {
            luminus_rules::Blocking::OnAVariable(luminus_rules::StuckOn::Local(local)) => {
                if !found.iter().any(|(other, _)| *other == local)
                    && check
                        .checker
                        .rules
                        .counting()
                        .in_hand(local)
                        .refused_as_none()?
                        == Some(true)
                {
                    let type_ = check.checker.rules.local_type(local);
                    found.push((local, type_));
                }
            }
            luminus_rules::Blocking::OnAVariable(luminus_rules::StuckOn::Neutral(neutral)) => {
                if let Some((_, _, arguments)) =
                    luminus_checker_state::roles::called(&check.checker.rules, neutral)
                {
                    for position in 0..arguments.count() {
                        work.push(
                            check
                                .checker
                                .rules
                                .converting()
                                .argument_at(arguments, position)?,
                        );
                    }
                }
            }
            luminus_rules::Blocking::Whole
            | luminus_rules::Blocking::OnAnUnknown
            | luminus_rules::Blocking::Suspended => {
                if let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
                    &mut check.asking(),
                    luminus_checker_asking::shapes::Stands::AsItStands,
                    value,
                )? {
                    for position in 0..arguments.count() {
                        work.push(
                            check
                                .checker
                                .rules
                                .converting()
                                .argument_at(arguments, position)?,
                        );
                    }
                }
            }
        }
    }
    Ok(found)
}

/// What reading a value keeps: the goal, the steps of the parts it asked,
/// the bytes, the list they are read as, and the facts the fields read:
/// for each integer read the equation of its bytes with its word, and for
/// each digit of a tag of the scope its equation with the number.
struct Reading<'r, 'g> {
    goal: &'r Goal<'g>,
    steps: &'r mut Vec<ProofStep>,
    bytes: &'r Bytes,
    read: Value,
    words: Vec<(Value, Value)>,
    /// The `Natural`, of which the reading makes its numbers.
    natural: Value,
}

/// The bytes as they are written: the contents written out, each at its
/// weak head, then what follows them.
struct Bytes {
    written: Vec<Value>,
    rest: Rest,
    /// The list after the contents written out, as it stands.
    after: Value,
}

/// What follows the contents written out.
enum Rest {
    /// Nothing: the list ends.
    End,
    /// `contents(numbers(values))`, which ends the list.
    Numbers(Value),
    /// A list no rule reads a byte of.
    Unknown,
}

/// Where the bytes of a scalar lie.
struct Window {
    /// The contents written out among them.
    written: Vec<Value>,
    /// The numbers of the stretch among them: from `at`, `count` of them.
    stretch: Option<(u64, u64)>,
}

impl Bytes {
    /// The bytes read in a loop to the first rest that is no constructor.
    fn of(check: &mut Asking<'_, '_>, bytes: Value) -> Stopping<Self> {
        let mut written = Vec::new();
        let mut rest = bytes;
        loop {
            let weak = check.typing().constructor_written(rest)?;
            let Some((_, Some(fields))) = luminus_checker_asking::shapes::called(
                check,
                luminus_checker_asking::shapes::Stands::AsItStands,
                weak,
            )?
            else {
                break;
            };
            match fields.count() {
                // `.Nil` at its parameter.
                1 => {
                    return Ok(Self {
                        written,
                        rest: Rest::End,
                        after: weak,
                    });
                }
                3 => {
                    written.push(check.checker.rules.converting().argument_at(fields, 1)?);
                    rest = check.checker.rules.converting().argument_at(fields, 2)?;
                }
                _ => break,
            }
        }
        let after = rest;
        let rest = match numbers_of(check, rest)? {
            Some(values) => Rest::Numbers(values),
            None => Rest::Unknown,
        };
        Ok(Self {
            written,
            rest,
            after,
        })
    }

    /// The list read, of the type `list`: the contents written out
    /// before what follows them.
    fn as_read(&self, check: &mut Searching<'_, '_>, list: Value) -> Stopping<Option<Value>> {
        let Some(content) = pointed_type(&mut check.asking(), list)? else {
            return Ok(None);
        };
        list_value(
            &mut check.asking(),
            content,
            &self.written,
            Some(self.after),
        )
    }

    /// The bytes from `start`, `size` of them; none past what is read.
    fn window(&self, start: u64, size: u64) -> Option<Window> {
        let length = self.written.len() as u64;
        let end = start.checked_add(size)?;
        let written = self
            .written
            .get(
                usize::try_from(start.min(length)).answer()?
                    ..usize::try_from(end.min(length)).answer()?,
            )?
            .to_vec();
        if end <= length {
            return Some(Window {
                written,
                stretch: None,
            });
        }
        match self.rest {
            Rest::Numbers(_) => {
                let from = start.max(length);
                Some(Window {
                    written,
                    stretch: Some((from - length, end - from)),
                })
            }
            Rest::End | Rest::Unknown => None,
        }
    }

    /// The values of the stretch, where there is one.
    fn values(&self) -> Option<Value> {
        match self.rest {
            Rest::Numbers(values) => Some(values),
            Rest::End | Rest::Unknown => None,
        }
    }
}

/// `values` where the bytes are `contents(numbers(values))`.
fn numbers_of(check: &mut Asking<'_, '_>, bytes: Value) -> Stopping<Option<Value>> {
    let Some(call) = luminus_checker_asking::library::library_call(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        bytes,
        &[Role::Contents],
    )?
    else {
        return Ok(None);
    };
    let [_, list] = call[..] else {
        return Ok(None);
    };
    Ok(
        match luminus_checker_asking::library::library_call(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            list,
            &[Role::Numbers],
        )?
        .as_deref()
        {
            Some([values]) => Some(*values),
            _ => None,
        },
    )
}

/// `layout(T)`, as the rules compute it; none where it is stuck, or
/// where the run plays no `layout`, which no layout is known by.
fn layout_of(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    held: Value,
) -> Stopping<Option<Value>> {
    let Some(layout) = check.checker.members.offered(Role::LayoutOf) else {
        return Ok(None);
    };
    let layout = luminus_checker_asking::library::applied(&mut check.asking(), layout, &[held])?;
    let weak = check.checker.rules.converting().weak_head(layout)?;
    Ok(check
        .checker
        .rules
        .converting()
        .layout_node(weak)?
        .map(|_| weak))
}

/// `size(T)` as a closed number.
fn closed_size(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    held: Value,
) -> Stopping<Option<u64>> {
    let Some(layout) = layout_of(&mut check.asking(), held)? else {
        return Ok(None);
    };
    let Some(size) = size_of(&mut check.asking(), layout)? else {
        return Ok(None);
    };
    closed_number(&mut check.checker.rules, size)
}

/// `size(T)`, `size_of(layout(T))`, as a value, closed or not, read by a
/// move through an instance of `Reinterpretable`, whose row names both.
pub fn size(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    of: Value,
) -> Stopping<Value> {
    let layout = check
        .checker
        .members
        .proved(Role::LayoutOf, Role::Reinterpretable)?;
    let size_of = check
        .checker
        .members
        .proved(Role::SizeOf, Role::Reinterpretable)?;
    let layout = luminus_checker_asking::library::applied(&mut check.asking(), layout, &[of])?;
    luminus_checker_asking::library::applied(&mut check.asking(), size_of, &[layout])
}

/// `Valid(T, bytes)`, the goal of a move from bytes to a cell, through an
/// instance of `Reinterpretable`, whose row names it.
pub fn goal(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    of: Value,
    bytes: Value,
) -> Stopping<Value> {
    let valid = check
        .checker
        .members
        .proved(Role::Valid, Role::Reinterpretable)?;
    luminus_checker_asking::library::applied(&mut check.asking(), valid, &[of, bytes])
}

/// `size_of(layout)`; none where the run plays no `size_of`, which no
/// size is known by.
fn size_of(check: &mut Asking<'_, '_>, layout: Value) -> Stopping<Option<Value>> {
    let Some(size_of) = check.checker.members.offered(Role::SizeOf) else {
        return Ok(None);
    };
    Ok(Some(luminus_checker_asking::library::applied(
        check,
        size_of,
        &[layout],
    )?))
}

/// The number a value is, where it is a closed `Natural`, `.Successor`
/// of one, or an integer of a fixed type, and fits a word. A
/// `.Successor` is read in a loop.
// tidy(decides shape): a closed number, a literal or the constructors of the `Natural`
fn closed_number(rules: &mut luminus_rules::Check<'_>, value: Value) -> Stopping<Option<u64>> {
    let mut above = 0u64;
    let mut value = value;
    loop {
        let weak = rules.converting().weak_head(value)?;
        match rules.typing().shape(weak)?.0 {
            Shape::Literal(literal) => {
                let words = match rules.literal(literal) {
                    LiteralShape::Natural { words, .. } => words,
                    LiteralShape::Word {
                        negative: false,
                        words,
                        ..
                    } => words,
                    LiteralShape::Offset { .. }
                    | LiteralShape::Word { .. }
                    | LiteralShape::List { .. } => return Ok(None),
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
            Shape::Constructed(_, node) if node.fields().count() == 0 => return Ok(Some(above)),
            Shape::Constructed(_, node) if node.fields().count() == 1 => {
                above = match above.checked_add(1) {
                    Some(above) => above,
                    None => return Ok(None),
                };
                value = rules.converting().argument_at(node.fields(), 0)?;
            }
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Neutral(_) => return Ok(None),
        }
    }
}

/// The words of a number, the lowest first.
fn words(number: u64) -> Vec<u32> {
    let mut words = vec![number as u32, (number >> 32) as u32];
    while words.last() == Some(&0) {
        words.pop();
    }
    words
}

/// The value a layout reads from the bytes at `start`, of the type
/// `held`.
fn value_at(
    check: &mut Searching<'_, '_>,
    reading: &mut Reading<'_, '_>,
    layout: Value,
    held: Value,
    start: u64,
) -> Stopping<Read> {
    check.nested(|check| value_here(check, reading, layout, held, start))
}

fn value_here(
    check: &mut Searching<'_, '_>,
    reading: &mut Reading<'_, '_>,
    layout: Value,
    held: Value,
    start: u64,
) -> Stopping<Read> {
    let not_read = Ok(Err(Unread::Because(NOT_READ)));
    let Some(node) = check.checker.rules.converting().layout_node(layout)? else {
        return not_read;
    };
    match node {
        LayoutNode::Scalar { kind, size, .. } => {
            let (Some(kind), Some(size)) = (
                check.checker.rules.converting().scalar_kind(kind)?,
                closed_number(&mut check.checker.rules, size)?,
            ) else {
                return not_read;
            };
            let Some(window) = reading.bytes.window(start, size) else {
                return Ok(Err(Unread::Because(NOT_LONG)));
            };
            if let Some(stretch) = window.stretch {
                if !window.written.is_empty() {
                    return not_read;
                }
                return Ok(stretch_scalar(check, reading, kind, held, stretch)?
                    .ok_or(Unread::Because(NOT_READ)));
            }
            let value = match kind {
                ScalarKind::Number { .. } => match integer(&mut check.asking(), held, &window)? {
                    Some(value) if word_read(check, reading, (held, value), (start, size))? => {
                        Some(value)
                    }
                    _ => None,
                },
                ScalarKind::Byte {} => byte(&mut check.asking(), &window)?,
                ScalarKind::Address {} => address(check, held, &window)?,
                ScalarKind::Code { .. } => None,
            };
            Ok(value.ok_or(Unread::Because(NOT_READ)))
        }
        LayoutNode::Record { fields, .. } => record(check, reading, held, fields, start, None),
        LayoutNode::Array { element, count } => array(check, reading, held, element, count, start),
        LayoutNode::Tagged {
            constructors,
            tag,
            start: begin,
            ..
        } => {
            let (Some(tag), Some(begin)) = (
                closed_number(&mut check.checker.rules, tag)?,
                closed_number(&mut check.checker.rules, begin)?,
            ) else {
                return not_read;
            };
            let Some(window) = reading.bytes.window(start, tag) else {
                return Ok(Err(Unread::Because(NOT_LONG)));
            };
            if window.stretch.is_some() {
                return not_read;
            }
            let count = choices(&mut check.checker.rules, constructors)?;
            let chosen = match tag_number(check, reading, &window.written, count)? {
                Ok(chosen) => chosen,
                Err(unread) => return Ok(Err(unread)),
            };
            let Some(chain) = chosen_record(&mut check.checker.rules, constructors, chosen)? else {
                return not_read;
            };
            record(check, reading, held, chain, start + begin, Some(chosen))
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
                closed_number(&mut check.checker.rules, held_number)?,
                closed_number(&mut check.checker.rules, niche)?,
                closed_number(&mut check.checker.rules, width)?,
                closed_number(&mut check.checker.rules, low)?,
            ) else {
                return not_read;
            };
            // The number of the niche, where its bytes are closed numbers,
            // names a constructor other than the one held; else the bytes
            // are the record of the one held.
            let Some(window) = reading.bytes.window(start + niche, width) else {
                return Ok(Err(Unread::Because(NOT_LONG)));
            };
            if window.stretch.is_some() {
                return not_read;
            }
            let chosen = match closed_bytes(&mut check.asking(), &window.written)? {
                Some(digits) => {
                    let number = digits
                        .iter()
                        .rev()
                        .fold(0u128, |number, digit| (number << 8) | u128::from(*digit));
                    let Some(other) = number.checked_sub(u128::from(low)) else {
                        return not_read;
                    };
                    let Some(other) = u64::try_from(other).answer() else {
                        return not_read;
                    };
                    if other < held_number {
                        other
                    } else {
                        other + 1
                    }
                }
                None => held_number,
            };
            let Some(chain) = chosen_record(&mut check.checker.rules, constructors, chosen)? else {
                return not_read;
            };
            record(check, reading, held, chain, start, Some(chosen))
        }
        LayoutNode::Unaligned { .. }
        | LayoutNode::Field { .. }
        | LayoutNode::Erased { .. }
        | LayoutNode::End { .. }
        | LayoutNode::Untagged { .. }
        | LayoutNode::Choice { .. }
        | LayoutNode::Last { .. } => not_read,
    }
}

/// A scalar wholly in the stretch `contents(numbers(values))`, at `at`
/// of it and `count` numbers long: an integer `from_numbers` of the
/// numbers there, by `numbers_at_read_as_integer`, and a `Byte`
/// `number_at`, by `number_at_reads_as_byte`, each lemma's instance a
/// hypothesis of the fields, its bound a part.
// tidy(drops_error): a stretch whose parts are not proved is not read (`Unread`): the decider of
// `Valid` says what it could not read
fn stretch_scalar(
    check: &mut Searching<'_, '_>,
    reading: &mut Reading<'_, '_>,
    kind: ScalarKind<Value>,
    held: Value,
    (at, count): (u64, u64),
) -> Stopping<Option<Value>> {
    let Some(values) = reading.bytes.values() else {
        return Ok(None);
    };
    let at = natural(check, reading.natural, at)?;
    let (made, lemma, first) = match kind {
        ScalarKind::Number { .. } => {
            let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                held,
            )?
            else {
                return Ok(None);
            };
            if arguments.count() != 2 {
                return Ok(None);
            }
            let (sign, width) = (
                check.checker.rules.converting().argument_at(arguments, 0)?,
                check.checker.rules.converting().argument_at(arguments, 1)?,
            );
            let Some(word) = check
                .typing()
                .type_of_value(values)?
                .map(|list| pointed_type(&mut check.asking(), list))
            else {
                return Ok(None);
            };
            let Some(word) = word? else {
                return Ok(None);
            };
            let count = natural(check, reading.natural, count)?;
            let (Some(dropped), Some(from_numbers)) = (
                luminus_checker_asking::library::offered_applied(
                    &mut check.asking(),
                    Role::Drop,
                    &[word, at, values],
                )?,
                bytes_member(check.checker, Role::FromNumbers),
            ) else {
                return Ok(None);
            };
            let Some(window) = luminus_checker_asking::library::offered_applied(
                &mut check.asking(),
                Role::Take,
                &[word, count, dropped],
            )?
            else {
                return Ok(None);
            };
            let made = luminus_checker_asking::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(from_numbers),
                &[sign, width, window],
            )?
            .0;
            (
                made,
                Role::NumbersAtReadAsInteger,
                vec![sign, width, values, at],
            )
        }
        ScalarKind::Byte {} => {
            let Some(number_at) = luminus_checker_asking::library::offered_applied(
                &mut check.asking(),
                Role::NumberAt,
                &[values, at],
            )?
            else {
                return Ok(None);
            };
            (number_at, Role::NumberAtReadsAsByte, vec![values, at])
        }
        ScalarKind::Address { .. } | ScalarKind::Code { .. } => return Ok(None),
    };
    let Some(lemma) = bytes_member(check.checker, lemma) else {
        return Ok(None);
    };
    let (_, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemma),
        &[],
    )?;
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(declared)
        .map_err(luminus_checker_state::checker::Stop::from)?;
    let mut given = first;
    for value in &given {
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, *value)?;
    }
    while telescope.given() < telescope.count() {
        let part = check.checker.rules.converting().parameter(&telescope)?;
        let Ok(proof) = reading.goal.named_part(check, part, &[], reading.steps)? else {
            return Ok(None);
        };
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, proof)?;
        given.push(proof);
    }
    let type_ = check.checker.rules.converting().result(&telescope)?;
    let proof = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemma),
        &given,
    )?
    .0;
    reading.words.push((proof, type_));
    Ok(Some(made))
}

/// How many constructors a chain of choices holds. O(the chain).
fn choices(check: &mut luminus_rules::Check<'_>, chain: Value) -> Stopping<u64> {
    let mut chain = chain;
    let mut count = 0u64;
    loop {
        match check.converting().layout_node(chain)? {
            Some(LayoutNode::Choice { rest, .. }) => {
                chain = rest;
                count += 1;
            }
            Some(LayoutNode::Last { .. }) => return Ok(count + 1),
            _ => return Ok(count),
        }
    }
}

/// The number of the constructor a tag of bytes names, the lowest byte
/// first: a closed number, or a number of the scope whose digit the
/// facts fix (`language/proofs.md`, The hole). Where a digit is neither
/// proved nor decided on the path, the splits on it; where no
/// constructor is left, not read.
fn tag_number(
    check: &mut Searching<'_, '_>,
    reading: &mut Reading<'_, '_>,
    bytes: &[Value],
    count: u64,
) -> Stopping<Result<u64, Unread>> {
    // The constructors whose number agrees with the digits read so far.
    let mut left: Vec<u64> = (0..count).collect();
    for (place, content) in bytes.iter().enumerate() {
        let shift = 8 * place as u32;
        let digit_of = |number: u64| number.checked_shr(shift).map_or(0, |high| high & 0xff);
        let Some(byte) = contents::initialized_value(&mut check.asking(), *content)? else {
            return Ok(Err(Unread::Because(NOT_READ)));
        };
        let Some(call) = luminus_checker_asking::library::library_call(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            byte,
            &[Role::Number],
        )?
        else {
            return Ok(Err(Unread::Because(NOT_READ)));
        };
        let [n] = call[..] else {
            return Ok(Err(Unread::Because(NOT_READ)));
        };
        let digit = match closed_number(&mut check.checker.rules, n)? {
            Some(digit) => digit,
            None => match digit_of_scope(check, reading, n, &left, digit_of)? {
                Ok(digit) => digit,
                Err(unread) => return Ok(Err(unread)),
            },
        };
        left.retain(|&number| digit_of(number) == digit);
    }
    Ok(match left[..] {
        [chosen] => Ok(chosen),
        _ => Err(Unread::Because(NOT_READ)),
    })
}

/// The digit a number of the scope is, of those the constructors left
/// have: the first `n == d` the driver proves; else the split on the
/// first not decided on the path. None left: no constructor.
// tidy(drops_error): one way of reading a digit among several: an equation not proved, failing or
// waiting, gives way to the split on the tag
// tidy(decides type_of_waiting): the type of a number of the scope a tag byte holds
fn digit_of_scope(
    check: &mut Searching<'_, '_>,
    reading: &mut Reading<'_, '_>,
    n: Value,
    left: &[u64],
    digit_of: impl Fn(u64) -> u64,
) -> Stopping<Result<u64, Unread>> {
    let Some(of) = check.checker.rules.converting().type_of_waiting(n)? else {
        return Ok(Err(Unread::Because(NOT_READ)));
    };
    let mut digits: Vec<u64> = left.iter().map(|&number| digit_of(number)).collect();
    digits.dedup();
    let decided: Vec<Value> = reading
        .goal
        .within()
        .map(|within| within.decided.clone())
        .unwrap_or_default();
    let mut undecided = None;
    for digit in digits {
        let Some(literal) = number_of(check, of, digit)? else {
            continue;
        };
        let Some(equation) = luminus_checker_asking::library::equation_goal(
            &mut check.asking(),
            reading.goal.at(),
            [of, n, literal],
        )?
        else {
            continue;
        };
        // The digit proved is a hypothesis of the fields: `read` compares
        // the tag's byte with the number of the constructor.
        if let Ok(proof) = reading
            .goal
            .named_part(check, equation, &[], reading.steps)?
        {
            reading.words.push((proof, equation));
            return Ok(Ok(digit));
        }
        let mut split_before = false;
        for &before in &decided {
            if check.asking().converts_where_it_stands(before, equation)? {
                split_before = true;
                break;
            }
        }
        if !split_before && undecided.is_none() {
            undecided = Some(Split::Equality {
                of,
                left: n,
                right: literal,
            });
        }
    }
    Ok(Err(match undecided {
        Some(split) => Unread::Splits(vec![split]),
        None => Unread::Because(NOT_READ),
    }))
}

/// The number `number` at the type `of`, by the rule of a number, the one
/// every literal of the source goes through (`Check::number`): it reads
/// the type by its role (`Check::numeric`), the `Natural` or an integer
/// type of a closed sign and width, so a digit is made at the type of the
/// byte it is compared with, whoever wrote that type. None where the
/// number is of no such type or does not fit it.
fn number_of(check: &mut Searching<'_, '_>, of: Value, number: u64) -> Stopping<Option<Value>> {
    let written = check.checker.rules.writing().written_typed(of)?;
    let expected = check.typing().as_expected(&written)?;
    let magnitude = words(number);
    let made = luminus_rules::Typing::part_apart(check, move |check| {
        Ok::<_, luminus_checker_state::checker::Stop>(check.typing().number(
            luminus_rules::Fresh::NEW,
            expected,
            false,
            &magnitude,
        )?)
    });
    match made {
        Ok(typed) => Ok(Some(check.typing().value(&typed)?)),
        Err(luminus_checker_state::checker::Stop::Refusal(refused))
            if matches!(
                refused.refusal(),
                luminus_rules::Refusal::Wrong(
                    luminus_rules::Wrong::DoesNotFit | luminus_rules::Wrong::NoNumber
                )
            ) =>
        {
            Ok(None)
        }
        Err(other) => Err(other),
    }
}

/// The chain of fields of the record of the constructor `chosen` in a
/// chain of choices.
fn chosen_record(
    check: &mut luminus_rules::Check<'_>,
    chain: Value,
    chosen: u64,
) -> Stopping<Option<Value>> {
    let mut chain = chain;
    let mut at = 0u64;
    let record = loop {
        match check.converting().layout_node(chain)? {
            Some(LayoutNode::Choice { record, .. }) if at == chosen => break record,
            Some(LayoutNode::Choice { rest, .. }) => {
                chain = rest;
                at += 1;
            }
            Some(LayoutNode::Last { record }) if at == chosen => break record,
            _ => return Ok(None),
        }
    };
    Ok(match check.converting().layout_node(record)? {
        Some(LayoutNode::Record { fields, .. }) => Some(fields),
        _ => None,
    })
}

/// The closed numbers of full bytes `number(n)`.
fn closed_bytes(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    contents: &[Value],
) -> Stopping<Option<Vec<u8>>> {
    let mut digits = Vec::with_capacity(contents.len());
    for content in contents {
        let Some(byte) = contents::initialized_value(&mut check.asking(), *content)? else {
            return Ok(None);
        };
        let Some(call) = luminus_checker_asking::library::library_call(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            byte,
            &[Role::Number],
        )?
        else {
            return Ok(None);
        };
        let [n] = call[..] else {
            return Ok(None);
        };
        let Some(digit) =
            closed_number(&mut check.checker.rules, n)?.and_then(|n| u8::try_from(n).answer())
        else {
            return Ok(None);
        };
        digits.push(digit);
    }
    Ok(Some(digits))
}

/// An integer of the type `held` from its bytes: `from_numbers` of the
/// numbers written there, then of `take(k, drop(j, values))` of the
/// stretch.
fn integer(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    held: Value,
    window: &Window,
) -> Stopping<Option<Value>> {
    let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        held,
    )?
    else {
        return Ok(None);
    };
    if arguments.count() != 2 {
        return Ok(None);
    }
    let (sign, width) = (
        check.checker.rules.converting().argument_at(arguments, 0)?,
        check.checker.rules.converting().argument_at(arguments, 1)?,
    );
    let Some(from_numbers) = bytes_member(check.checker, Role::FromNumbers) else {
        return Ok(None);
    };
    // The numbers are of the type `from_numbers` reads a list of.
    let (from_numbers, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(from_numbers),
        &[],
    )?;
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(declared)
        .map_err(luminus_checker_state::checker::Stop::from)?;
    luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, sign)?;
    luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, width)?;
    let list = check.checker.rules.converting().parameter(&telescope)?;
    let Some(word) = pointed_type(&mut check.asking(), list)? else {
        return Ok(None);
    };
    let mut numbers = Vec::with_capacity(window.written.len());
    for content in &window.written {
        let Some(byte) = contents::initialized_value(&mut check.asking(), *content)? else {
            return Ok(None);
        };
        let Some(call) = luminus_checker_asking::library::library_call(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            byte,
            &[Role::Number],
        )?
        else {
            return Ok(None);
        };
        let [n] = call[..] else {
            return Ok(None);
        };
        numbers.push(n);
    }
    let Some(values) = list_value(&mut check.asking(), word, &numbers, None)? else {
        return Ok(None);
    };
    Ok(Some(
        luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Value(from_numbers),
            &[sign, width, values],
        )?
        .0,
    ))
}

/// The equation of the bytes of an integer read with its word,
/// `take(size, drop(start, bytes)) == contents(fixed_integer_bytes(x))`,
/// a part of the goal the rules of the library prove, kept as a
/// hypothesis of the fields: `rep` gives the word only where a rule that
/// compares opens it, so the closure meets the word, and the rules on it,
/// through this equation.
// tidy(drops_error): a word whose equation is not proved is not read (`Unread`): the decider of
// `Valid` says what it could not read
fn word_read(
    check: &mut Searching<'_, '_>,
    reading: &mut Reading<'_, '_>,
    (held, value): (Value, Value),
    (start, size): (u64, u64),
) -> Stopping<bool> {
    let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        held,
    )?
    else {
        return Ok(false);
    };
    if arguments.count() != 2 {
        return Ok(false);
    }
    let (sign, width) = (
        check.checker.rules.converting().argument_at(arguments, 0)?,
        check.checker.rules.converting().argument_at(arguments, 1)?,
    );
    let Some(list) = check.typing().type_of_value(reading.read)? else {
        return Ok(false);
    };
    let Some(content) = pointed_type(&mut check.asking(), list)? else {
        return Ok(false);
    };
    let Some(byte) = pointed_type(&mut check.asking(), content)? else {
        return Ok(false);
    };
    let (start, size) = (
        natural(check, reading.natural, start)?,
        natural(check, reading.natural, size)?,
    );
    let (Some(dropped), Some(word)) = (
        luminus_checker_asking::library::offered_applied(
            &mut check.asking(),
            Role::Drop,
            &[content, start, reading.read],
        )?,
        luminus_checker_asking::library::offered_applied(
            &mut check.asking(),
            Role::FixedIntegerBytes,
            &[sign, width, value],
        )?,
    ) else {
        return Ok(false);
    };
    let (Some(window), Some(word)) = (
        luminus_checker_asking::library::offered_applied(
            &mut check.asking(),
            Role::Take,
            &[content, size, dropped],
        )?,
        luminus_checker_asking::library::offered_applied(
            &mut check.asking(),
            Role::Contents,
            &[byte, word],
        )?,
    ) else {
        return Ok(false);
    };
    let Some(equation) = luminus_checker_asking::library::equation_goal(
        &mut check.asking(),
        reading.goal.at(),
        [list, window, word],
    )?
    else {
        return Ok(false);
    };
    let Ok(proof) = reading
        .goal
        .named_part(check, equation, &[], reading.steps)?
    else {
        return Ok(false);
    };
    reading.words.push((proof, equation));
    Ok(true)
}

/// A closed `Natural`, of `natural`, the former.
fn natural(check: &mut Searching<'_, '_>, natural: Value, number: u64) -> Stopping<Value> {
    check
        .typing()
        .natural_of(natural, &words(number))?
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// A `Byte` from its byte, the content written there.
fn byte(check: &mut Asking<'_, '_>, window: &Window) -> Stopping<Option<Value>> {
    match window.written[..] {
        [content] => contents::initialized_value(check, content),
        _ => Ok(None),
    }
}

/// An address of the type `held`, `Pointer(T)`, from the eight pieces of
/// one address `of`, in order: `address_as(of, T = T)`.
fn address(check: &mut Searching<'_, '_>, held: Value, window: &Window) -> Stopping<Option<Value>> {
    let mut of = None;
    for (place, content) in window.written.iter().enumerate() {
        let Some(byte) = contents::initialized_value(&mut check.asking(), *content)? else {
            return Ok(None);
        };
        let Some(call) = luminus_checker_asking::library::library_call(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            byte,
            &[Role::Piece],
        )?
        else {
            return Ok(None);
        };
        let [pointed, address, k] = call[..] else {
            return Ok(None);
        };
        if closed_number(&mut check.checker.rules, k)? != Some(place as u64) {
            return Ok(None);
        }
        match of {
            None => of = Some((pointed, address)),
            Some((_, first)) => {
                if !check.asking().converts_where_it_stands(first, address)? {
                    return Ok(None);
                }
            }
        }
    }
    let Some((pointed, of)) = of else {
        return Ok(None);
    };
    let Some(target) = pointed_type(&mut check.asking(), held)? else {
        return Ok(None);
    };
    let Some(address_as) = bytes_member(check.checker, Role::AddressAs) else {
        return Ok(None);
    };
    Ok(Some(
        luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(address_as),
            &[pointed, target, of],
        )?
        .0,
    ))
}

/// An array of the type `held` from its cells, each read by the layout
/// of the element at its place: the list of `.Initialized` of each,
/// seen as the array by `cells_as_array`, whose length is a part.
fn array(
    check: &mut Searching<'_, '_>,
    reading: &mut Reading<'_, '_>,
    held: Value,
    element: Value,
    count: Value,
    start: u64,
) -> Stopping<Read> {
    let not_read = Ok(Err(Unread::Because(NOT_READ)));
    let Some(array) =
        luminus_checker_asking::library::array_type(&mut check.asking().checker.rules, held)?
    else {
        return not_read;
    };
    let Some(element_size) = size_of(&mut check.asking(), element)? else {
        return Ok(Err(Unread::Because(NOT_WHOLE)));
    };
    let (Some(element_size), Some(count)) = (
        closed_number(&mut check.checker.rules, element_size)?,
        closed_number(&mut check.checker.rules, count)?,
    ) else {
        return Ok(Err(Unread::Because(NOT_WHOLE)));
    };
    let mut items = Vec::with_capacity(usize::try_from(count).answer().unwrap_or(0));
    for index in 0..count {
        match value_at(
            check,
            reading,
            element,
            array.held,
            start + index * element_size,
        )? {
            Ok(value) => items.push(value),
            Err(unread) => return Ok(Err(unread)),
        }
    }
    let content = match check.checker.needed_by_proof(Role::Content) {
        Ok(content) => content,
        Err(not_played) => return Ok(Err(Unread::NotPlayed(not_played))),
    };
    if let Err(not_played) = check.checker.needed_by_proof(Role::List) {
        return Ok(Err(Unread::NotPlayed(not_played)));
    }
    let cells = initialized_cells(&mut check.asking(), content, array.held, &items)?
        .ok_or_else(luminus_rules::Wrong::malformed)?;
    let seen = match check.checker.needed_by_proof(Role::CellsAsArray) {
        Ok(seen) => seen.target(check.checker),
        Err(not_played) => return Ok(Err(Unread::NotPlayed(not_played))),
    };
    // The length of the cells, `.Reflexivity`: the proof is a value of the
    // array's own, which the array stays when written back.
    let (_, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(seen),
        &[],
    )?;
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(declared)
        .map_err(luminus_checker_state::checker::Stop::from)?;
    for value in [array.held, array.length, cells] {
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, value)?;
    }
    let long = check.checker.rules.converting().parameter(&telescope)?;
    let Some([of, left, right]) = check.checker.rules.converting().equal_sides(long)? else {
        return Ok(Err(Unread::Because(NOT_READ)));
    };
    // The count is closed and the cells are written out, so the two sides
    // convert.
    if !check.asking().converts_where_it_stands(left, right)? {
        return Ok(Err(Unread::Because(NOT_READ)));
    }
    let Some((long, _)) = contents::reflexive(&mut check.asking(), of, left, right)? else {
        return Ok(Err(Unread::Because(NOT_READ)));
    };
    let made = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(seen),
        &[array.held, array.length, cells, long],
    )?
    .0;
    Ok(Ok(made))
}

/// `T` of a former of one argument at it, as `Pointer(T)` or `List(T)`.
fn pointed_type(check: &mut Asking<'_, '_>, held: Value) -> Stopping<Option<Value>> {
    let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        held,
    )?
    else {
        return Ok(None);
    };
    if arguments.count() != 1 {
        return Ok(None);
    }
    Ok(Some(
        check.checker.rules.converting().argument_at(arguments, 0)?,
    ))
}

/// The member that plays a role, offered: none where the run plays none,
/// and the reader finds no proof by it.
fn bytes_member(check: &mut Checker<'_>, name: Role) -> Option<Target> {
    let played = check.members.offered(name)?;
    Some(played.target(check))
}

/// A list of these values of the type `held`, before `tail` where there
/// is one.
fn list_value(
    check: &mut Asking<'_, '_>,
    held: Value,
    items: &[Value],
    tail: Option<Value>,
) -> Stopping<Option<Value>> {
    let (Some(nil), Some(prepend)) = (
        constructor_at(check.checker, Role::List, ListForm::Nil.number()),
        constructor_at(check.checker, Role::List, ListForm::Prepend.number()),
    ) else {
        return Ok(None);
    };
    let mut list = match tail {
        Some(tail) => tail,
        None => {
            luminus_checker_asking::unify::applied(
                check,
                luminus_rules::Callee::Member(nil),
                &[held],
            )?
            .0
        }
    };
    for item in items.iter().rev() {
        list = luminus_checker_asking::unify::applied(
            check,
            luminus_rules::Callee::Member(prepend),
            &[held, *item, list],
        )?
        .0;
    }
    Ok(Some(list))
}

/// The cells `.Initialized` of each value, a list of `Content(T)`.
fn initialized_cells<'s>(
    check: &mut Asking<'_, 's>,
    content: Played<'s>,
    held: Value,
    items: &[Value],
) -> Stopping<Option<Value>> {
    let initialized = content
        .constructors(&check.checker.members)
        .and_then(|constructors| ContentForm::Initialized.number().item(constructors))
        .ok_or_else(luminus_rules::Wrong::malformed)?
        .member;
    let initialized = content.of_its_block(check.checker, initialized);
    let cell_type = luminus_checker_asking::library::applied(check, content, &[held])?;
    let mut cells = Vec::with_capacity(items.len());
    for item in items {
        cells.push(
            luminus_checker_asking::unify::applied(
                check,
                luminus_rules::Callee::Member(initialized),
                &[held, *item],
            )?
            .0,
        );
    }
    list_value(check, cell_type, &cells, None)
}

/// A record read from the bytes, along the links of its layout: the
/// constructor `chosen` of the type, or its one constructor or tuple.
fn record(
    check: &mut Searching<'_, '_>,
    reading: &mut Reading<'_, '_>,
    held: Value,
    chain: Value,
    start: u64,
    chosen: Option<u64>,
) -> Stopping<Read> {
    let not_read = Ok(Err(Unread::Because(NOT_READ)));
    // The fields, read through the one reader of a record's fields: of
    // the tuple type, or of the constructor chosen at the type's
    // arguments, each given once.
    let weak = check.checker.rules.converting().weak_head(held)?;
    let record = match luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        weak,
    )? {
        None if luminus_checker_asking::shapes::kind(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            weak,
        )? == luminus_checker_asking::shapes::Kind::TupleType =>
        {
            Some(check.checker.rules.writing().tuple_fields(weak)?)
        }
        Some((former, _)) => {
            let Some(constructors) = check
                .checker
                .members
                .constructors(former.block, former.member)
            else {
                return not_read;
            };
            let place = usize::try_from(chosen.unwrap_or(0))
                .answer()
                .unwrap_or(usize::MAX);
            match ConstructorNumber::each(constructors.len()).nth(place) {
                Some(number) => check
                    .checker
                    .rules
                    .writing()
                    .constructor_fields_of(weak, number)?,
                None => None,
            }
        }
        _ => None,
    };
    let Some(mut record) = record else {
        return not_read;
    };
    let mut chain = chain;
    loop {
        match check.checker.rules.converting().layout_node(chain)? {
            Some(LayoutNode::End {}) => break,
            Some(LayoutNode::Field {
                offset,
                layout,
                rest,
            }) => {
                let Some(offset) = closed_number(&mut check.checker.rules, offset)? else {
                    return not_read;
                };
                let Some(field_type) = check.checker.rules.writing().next_record_field(&record)?
                else {
                    return not_read;
                };
                let value = match value_at(check, reading, layout, field_type, start + offset)? {
                    Ok(value) => value,
                    Err(unread) => return Ok(Err(unread)),
                };
                luminus_checker_asking::unify::give_record_field(
                    &mut check.asking(),
                    &mut record,
                    value,
                )?;
                chain = rest;
            }
            // `whole` refuses an erased field.
            _ => return Ok(Err(Unread::Because(NOT_WHOLE))),
        }
    }
    Ok(check
        .checker
        .rules
        .writing()
        .record_value(&record)?
        .ok_or(Unread::Because(NOT_READ)))
}
