//! `Valid(T, bytes)`: that a list of contents of `Byte` is a value of
//! `T` (`language/proofs.md`, `Valid`); `Kept`, and `Bounded`.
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
//! LUS3005 where the hole fails, naming what failed.
//!
//! The parts, each a module: the reading of the bytes as a value by the
//! walk over the layout (`reading.rs`), and the deciders of `Kept`
//! (`kept.rs`) and `Bounded` (`bounded.rs`). Here: the decider of `Valid`
//! and the proof of its fields.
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

mod bounded;
mod kept;
mod reading;

pub use bounded::bounded;
pub use kept::kept;
pub use reading::{goal, size};

use reading::*;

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

use crate::contents;
use luminus_checker_goals::answer::{Answer, Failure, Proof, Said};
use luminus_checker_goals::goal::{Goal, Split};
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::{Answered as _, Reading as _, Stopping};
use luminus_checker_state::roles::{NotPlayed, Played};
use luminus_names::role_table::Role;

/// The decider of `Valid(T, bytes)` (`table.rs`).
pub fn valid(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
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
