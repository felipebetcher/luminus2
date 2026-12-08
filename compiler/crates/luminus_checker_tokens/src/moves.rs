//! The moves the search writes, and what a request takes of a token by
//! part and by content (`language/tokens.md`, The moves).
//!
//! A move is a call through the instance of a trait of `memory.lus` at
//! the token's former, bound in front of the statement: `split` and
//! `joined` through `Fractional`, `forgotten` through `Forgettable`, and
//! `thaw` and `freeze` through `Freezable` (`frozen.rs`). The instance is
//! the one the table holds at the former's slot, or at a spine head `r.f`
//! the field of `r` whose type is the trait at a family headed by `r.f`
//! (`instance_of`); it is applied to the token's arguments but those its
//! family abstracts, which are the former's binders but its part for
//! `Fractional`, as the rules check (`known.rs`, `is_instance`), and its
//! premises are decided where the move's statement ends. So no move names
//! a former: Iris's proof mode splits any predicate with a `Fractional`
//! instance by one rule (`bi/lib/fractional.v`), and Lean writes an
//! operation as the projection of the instance it found,
//! `@HAdd.hAdd α β γ inst a b` (`Stopping/App.lean`). The search knows the
//! part of a token by the type of its binder, so it abstracts the family
//! itself where Iris asks `AsFractional`.
//!
//! Time: a move is the instance, a lookup of the table or a read of the
//! fields of the record a spine projects from, and one call through it,
//! each bound in front of the statement; a part taken asks two decided
//! goals at most, a content one; the arithmetic of two closed parts is
//! O(the words of their numbers). Space: the arguments of the call.

use crate::call::role_head;
use crate::moves::mend::piece_at;
use crate::moves::mend::viewed::viewed_back;
use crate::search::Found;
use crate::search::address::{cast_in_front, cast_to, cut_down};
use crate::search::errors::named;
use crate::search::errors::{budget, content_differs, missing, no_room};
use crate::search::request::{
    Proved, Same, argument_of, at_class, candidates, prove, same_argument,
};
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::token_requests::Head;
use luminus_checker_asking::token_requests::is_open;
use luminus_checker_asking::token_requests::{Asked, Held, read};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Stop, Stopping, node as at_node};
use luminus_checker_state::waited::{AnswerOrWait, Waited};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::terms::Unknown;
use luminus_rules::{Fresh, Local, Typed, Value};

/// The instance of a trait of the moves at the former of a token
/// (`language/tokens.md`, The moves): the member the table holds at the
/// slot of the trait and the former, and the arguments of the token's
/// type it is applied to, all but its part, in order, as its type states
/// them (`luminus_rules`, `known.rs`, `is_instance`). Its premises are
/// left out, for the end of the move's statement to decide. None where
/// the table holds none, or the former is of the block in work, which no
/// block before it can give an instance.
pub struct Instance<'s> {
    of: InstanceOf<'s>,
    arguments: Vec<Value>,
}

impl<'s> Instance<'s> {
    /// The type of the instance where it is a member of the table: the
    /// trait at its arguments past its binders. None of a field of a
    /// record.
    pub(crate) fn trait_at(&self, check: &mut Tokens<'_, 's>) -> Stopping<Option<Value>> {
        let InstanceOf::Member(block, member) = self.of else {
            return Ok(None);
        };
        let target = check.checker.rules.import(block, member);
        Ok(Some(check.typing().declared_type_of(target)?))
    }

    /// The type of the instance where it is a member of the table, as a
    /// mention of it at a site of its own types it: what is read of it
    /// goes into a term, as the family of a shell does, at the levels of
    /// the block. None of a field of a record.
    pub(crate) fn trait_mentioned(&self, check: &mut Tokens<'_, 's>) -> Stopping<Option<Value>> {
        let InstanceOf::Member(block, member) = self.of else {
            return Ok(None);
        };
        let target = check.checker.rules.import(block, member);
        Ok(Some(
            luminus_checker_asking::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(target),
                &[],
            )?
            .1,
        ))
    }
}

/// Where an instance is: a member the table holds, or a field of the
/// record a spine head projects from.
enum InstanceOf<'s> {
    Member(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
    ),
    Field(Value, u32),
}

/// What an instance of a trait of the moves is applied to, of the
/// arguments of the token's type: all but its part, for `Fractional`,
/// whose family abstracts the part; none, for one whose family abstracts
/// every argument it does not fix, as `Forgettable`'s.
#[derive(Clone, Copy)]
pub enum Applied {
    ButPart,
    Nothing,
}

/// The instance of `Fractional` at the head of a token.
fn fractional<'s>(
    check: &mut luminus_checker_asking::view::Asking<'_, 's>,
    held: &Held,
) -> Stopping<Option<Instance<'s>>> {
    let Some(asked) = read(&mut check.asking(), held.type_)? else {
        return Ok(None);
    };
    instance_of(
        &mut check.asking(),
        Role::Fractional,
        &asked,
        Applied::ButPart,
    )
}

/// The instance of a trait of the moves at the head of a token: at a
/// declared former, the one the table holds at its slot; at a spine `r.f`, as
/// `A.Owned` of an allocator, the field of the record `r` whose type,
/// past its binders, is `Fractional` of a family headed by `r.f`, as a
/// field of a class of Lean that is an instance of another is one at its
/// own projection (`instance` on a structure's parent projection).
pub fn instance_of<'s>(
    check: &mut luminus_checker_asking::view::Asking<'_, 's>,
    role: Role,
    asked: &Asked,
    applied: Applied,
) -> Stopping<Option<Instance<'s>>> {
    let Some(trait_) = check.checker.members.offered(role) else {
        return Ok(None);
    };
    let of = match (&asked.head, asked.function) {
        (Head::Former(former), _) => match check.checker.instance_told((trait_.key(), *former))? {
            Some((Some(block), member)) => InstanceOf::Member(block, member),
            Some((None, _)) | None => return Ok(None),
        },
        (Head::Spine { .. }, Some(function)) => {
            match field_instance(&mut check.asking(), function, role)? {
                Some((record, field)) => InstanceOf::Field(record, field),
                None => return Ok(None),
            }
        }
        (Head::Spine { .. }, None) => return Ok(None),
    };
    let arguments = match applied {
        Applied::ButPart => asked
            .arguments
            .iter()
            .enumerate()
            .filter(|&(position, _)| Some(position) != asked.roles.part)
            .map(|(_, &argument)| argument)
            .collect(),
        Applied::Nothing => Vec::new(),
    };
    Ok(Some(Instance { of, arguments }))
}

/// The field of the record a spine `r.f` projects from that is an instance
/// of the trait at it: the record and the number of the field, of those the
/// rules read (`luminus_rules_conversion`, `known.rs`, `instances_at_field`), the one
/// whose type is headed by the trait. None where the spine is no
/// projection or no field is. O(the fields of the record), each read past
/// its binders.
fn field_instance(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    function: Value,
    trait_: Role,
) -> Stopping<Option<(Value, u32)>> {
    for instance in check
        .checker
        .rules
        .converting()
        .instances_at_field(function)?
    {
        let Some((asked, _)) = luminus_checker_asking::shapes::called(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            instance.type_,
        )?
        else {
            continue;
        };
        if luminus_checker_state::roles::plays(check.checker, asked.block, asked.member, trait_) {
            return Ok(Some((instance.record, instance.field)));
        }
    }
    Ok(None)
}

/// The instance of `Fractional` at the former of a token, or LUS4019
/// where it has none: a token whose former has no instance has no part
/// that splits (`language/proofs.md`, `Splits`).
fn fractional_or_refused<'s>(
    check: &mut luminus_checker_asking::view::Asking<'_, 's>,
    node: Node,
    held: &Held,
) -> Stopping<Instance<'s>> {
    match fractional(&mut check.asking(), held)? {
        Some(instance) => Ok(instance),
        None => {
            let token = luminus_checker_report::printer::printed(check.checker, held.type_);
            Err(check.checker.error_found_by(
                Code::AccessNotWhole,
                "proofs.md#splits",
                at_node(node),
                Message::new(
                    "the token `{token}` is split by part, and its former has no instance of `Fractional`",
                )
                .with("token", Named::Text(token)),
            ))
        }
    }
}

/// A token split into two at parts `p` and `q`, whose sum is its part as
/// conversion reads it: `instance.split(p, q, whole)` of its former's
/// instance of `Fractional`, bound in front of the statement.
pub(crate) fn split(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
    (p, q): (Value, Value),
) -> Stopping<(Held, Held)> {
    let instance = fractional_or_refused(&mut check.asking(), node, held)?;
    let p = value_operand(check, node, p)?;
    let q = value_operand(check, node, q)?;
    let whole = token_operand(check, node, held)?;
    let made = moved_through(
        check,
        node,
        &instance,
        "split",
        vec![("p", p), ("q", q), ("whole", whole)],
        2,
    )?;
    Ok((
        held_local(&mut check.checker.rules, made[0])?,
        held_local(&mut check.checker.rules, made[1])?,
    ))
}

/// Two pieces at one address joined into one:
/// `instance.join(p, q, left, right)` of their former's instance of
/// `Fractional`, `p` and `q` the parts of the two.
pub(crate) fn joined(
    check: &mut Tokens<'_, '_>,
    node: Node,
    left: Held,
    right: Held,
) -> Stopping<Held> {
    let instance = fractional_or_refused(&mut check.asking(), node, &left)?;
    let part_of = |check: &mut Tokens<'_, '_>, held: &Held| -> Stopping<Value> {
        let asked =
            read(&mut check.asking(), held.type_)?.ok_or(luminus_rules::Wrong::malformed())?;
        let position = asked.roles.part.ok_or(luminus_rules::Wrong::malformed())?;
        Ok(asked.arguments[position])
    };
    let p = part_of(check, &left)?;
    let q = part_of(check, &right)?;
    let p = value_operand(check, node, p)?;
    let q = value_operand(check, node, q)?;
    let left = token_operand(check, node, &left)?;
    let right = token_operand(check, node, &right)?;
    let made = moved_through(
        check,
        node,
        &instance,
        "join",
        vec![("p", p), ("q", q), ("left", left), ("right", right)],
        1,
    )?;
    held_local(&mut check.checker.rules, made[0])
}

/// The part asked taken of a token (`language/tokens.md`, What a request
/// takes): the token where it holds that part; where decided equality
/// proves the two the same, the token cast to the part asked; where
/// decided arithmetic proves the part asked `q` below the part held `p`,
/// `q` split off it by
/// `split_part`, the rest `part_rest(p, q, below)` staying in scope,
/// which conversion reads as `p` less `q`, so the split takes the token
/// as it is; LUS4019 otherwise. VeriFast leaves the term `g - t` the same
/// way, guarded by `0 < t < g` (`assertions.ml`, `match_coef`). Where
/// neither is proved and one decision waits on an unknown not solved
/// yet, the request waits with the token, and nothing is written
/// (`waiting.rs`). Two decided goals at most.
// tidy(waits carried): passes: a part compared that waits passes up with what it holds
pub(crate) fn part_taken(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    address: Option<Value>,
    held: Held,
    position: usize,
    moves: bool,
) -> Stopping<Taken> {
    // A comparison that waits keeps the token chosen with the wait: the
    // request is deferred with it (`Found::Deferred`).
    let compared = match Waited::keeping(part_compared(check, node, asked, &held, position))? {
        AnswerOrWait::Answer(compared) => compared,
        AnswerOrWait::Waits(on) => return Ok(Taken::Waits { held, on }),
    };
    part_taken_as(
        check,
        node,
        asked,
        (address, held, position),
        compared,
        moves,
    )
}

/// As `part_taken`, the part already compared (`part_compared`).
pub(crate) fn part_taken_as(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    (address, held, position): (Option<Value>, Held, usize),
    compared: Parts,
    moves: bool,
) -> Stopping<Taken> {
    let wanted = asked.arguments[position];
    let has = argument_of(check, held.type_, position)?;
    let below = match compared {
        Parts::Holds => return Ok(Taken::Held(held)),
        Parts::Short => return Err(part_short(check, node, asked, address, &held, position)),
        _ if !moves => return Err(no_room(check.checker, node)),
        Parts::Same => return Ok(Taken::Held(cast_to(check, node, held, asked, &[position])?)),
        Parts::Below(below) => below,
    };
    let rest = check
        .checker
        .needed(Role::PartRest, at_node(node), "a part taken from a token")?;
    let rest =
        luminus_checker_asking::library::applied(&mut check.asking(), rest, &[has, wanted, below])?;
    // Of two closed parts the rest is written as the closed part it
    // computes to, which converts with it.
    let rest = match closed_rest(&mut check.asking(), node, has, wanted)? {
        Some(closed) => closed,
        None => rest,
    };
    let (taken, _) = split(check, node, &held, (wanted, rest))?;
    Ok(Taken::Held(taken))
}

/// What a request takes of a token by part: the token, or the token and
/// the unknown the comparison of its part waits on: a wait that carries
/// the token chosen, which the request is deferred with
/// (`Found::Deferred`).
// tidy(keeps_wait): a wait that carries the token chosen, which the request is deferred with
// (`Found::Deferred`)
pub(crate) enum Taken {
    Held(Held),
    Waits { held: Held, on: Unknown },
}

/// The part a request asks compared with the part a token holds, by the
/// two decided goals of `part_taken`, which writes nothing.
pub(crate) enum Parts {
    /// The token holds the part asked as it stands, or the part asked is
    /// open.
    Holds,
    /// Decided equality proves the two the same.
    Same,
    /// Decided arithmetic proves the part asked below: the proof.
    Below(Value),
    /// Neither is proved, and nothing waits; where one decision waits on
    /// an unknown, the comparison waits on it (`Stop::Waits`).
    Short,
}

/// The two decided goals of `part_taken`, the part asked the same as the
/// part held, then below it, asked aside: equal first, since a branch
/// that contradicts proves both, and leaves nothing, as the paths around
/// it do. A budget passed is LUS9002.
pub(crate) fn part_compared(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    held: &Held,
    position: usize,
) -> Stopping<Parts> {
    let wanted = asked.arguments[position];
    let has = argument_of(check, held.type_, position)?;
    if is_open(&mut check.asking(), wanted)?
        || check.asking().converts_where_it_stands(wanted, has)?
    {
        return Ok(Parts::Holds);
    }
    // Not proved the same where that waits: below may still be proved,
    // and the comparison waits only where it is not.
    let same_waits = match Waited::keeping(same_argument(
        check,
        node,
        asked.types[position],
        has,
        wanted,
        false,
    ))? {
        AnswerOrWait::Answer(Same::Converts) => return Ok(Parts::Holds),
        AnswerOrWait::Answer(Same::Proved(_)) => return Ok(Parts::Same),
        AnswerOrWait::Answer(Same::Stopped(spent)) => {
            return Err(budget(check.checker, node, spent));
        }
        AnswerOrWait::Waits(on) => Some(on),
        AnswerOrWait::Answer(Same::Apart | Same::Doubt(_)) => None,
    };
    let below = luminus_rules::Typing::aside(check, |check| {
        let less =
            check
                .checker
                .needed(Role::PartLess, at_node(node), "a part taken from a token")?;
        let goal =
            luminus_checker_asking::library::applied(&mut check.asking(), less, &[wanted, has])?;
        Ok(match prove(check, node, goal)? {
            Proved::Yes(proof) => Parts::Below(proof),
            Proved::Stopped(spent) => return Err(budget(check.checker, node, spent)),
            Proved::No(_) => Parts::Short,
        })
    })?;
    match (below, same_waits) {
        (Parts::Short, Some(on)) => Err(luminus_checker_state::checker::waits(on)),
        (below, _) => Ok(below),
    }
}

/// `a / b` less `c / d`, where both are closed: `(a d - c b) / (b d)`.
fn closed_rest(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    node: Node,
    has: Value,
    wanted: Value,
) -> Stopping<Option<Value>> {
    let (Some((a, b)), Some((c, d))) = (
        closed_part(&mut check.asking(), has)?,
        closed_part(&mut check.asking(), wanted)?,
    ) else {
        return Ok(None);
    };
    use luminus_structures::natural::{difference, product};
    let Some(top) = difference(&product(&a, &d), &product(&c, &b)) else {
        return Ok(None);
    };
    if top.is_empty() {
        return Ok(None);
    }
    let bottom = product(&b, &d);
    let (Some(top), Some(bottom)) = (
        natural(&mut check.asking(), node, &top)?,
        natural(&mut check.asking(), node, &bottom)?,
    ) else {
        return Ok(None);
    };
    // A rest is asked: `part_rest`'s row names `part_fraction`.
    let fraction = check
        .checker
        .members
        .proved(Role::PartFraction, Role::PartRest)?;
    Ok(Some(luminus_checker_asking::library::applied(
        &mut check.asking(),
        fraction,
        &[top, bottom],
    )?))
}

/// The part 1, the whole, as a value: `part_fraction(1, 1)`, which the
/// whole access a contradiction answers with reads.
pub fn whole_part(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    node: Node,
) -> Stopping<Value> {
    const WHOLE: &str = "the whole access a contradiction answers with";
    let fraction = check
        .checker
        .needed(Role::PartFraction, at_node(node), WHOLE)?;
    let natural = check.checker.needed(Role::Natural, at_node(node), WHOLE)?;
    let one = closed_natural(&mut check.asking(), natural, &[1])?;
    luminus_checker_asking::library::applied(&mut check.asking(), fraction, &[one, one])
}

/// The top and the bottom of a closed part, in lowest terms.
fn closed_part(check: &mut Asking<'_, '_>, part: Value) -> Stopping<Option<(Vec<u32>, Vec<u32>)>> {
    let (Some(top), Some(bottom)) = (
        luminus_checker_asking::library::offered_applied(check, Role::PartTop, &[part])?,
        luminus_checker_asking::library::offered_applied(check, Role::PartBottom, &[part])?,
    ) else {
        return Ok(None);
    };
    let top = check.checker.rules.converting().weak_head(top)?;
    let bottom = check.checker.rules.converting().weak_head(bottom)?;
    match (
        check.checker.rules.converting().closed_natural(top)?,
        check.checker.rules.converting().closed_natural(bottom)?,
    ) {
        (Some(top), Some(bottom)) => Ok(Some((top, bottom))),
        _ => Ok(None),
    }
}

/// A closed `Natural` as a value.
fn natural(check: &mut Asking<'_, '_>, node: Node, words: &[u32]) -> Stopping<Option<Value>> {
    let _ = node;
    let Some(natural) = check.checker.members.offered(Role::Natural) else {
        return Ok(None);
    };
    Ok(Some(closed_natural(check, natural, words)?))
}

/// A closed number of the member that plays `Natural`.
fn closed_natural<'s>(
    check: &mut Asking<'_, 's>,
    natural: luminus_checker_state::roles::Played<'s>,
    words: &[u32],
) -> Stopping<Value> {
    let of = luminus_checker_asking::library::applied(check, natural, &[])?;
    let typed = check.checker.rules.writing().written_typed(of)?;
    let expected = check.typing().as_expected(&typed)?;
    let typed = check.typing().number(Fresh::NEW, expected, false, words)?;
    Ok(check.typing().value(&typed)?)
}

/// The content asked of a token: the token where its content is that one;
/// where `.Uninitialized` is asked of a content of class `free`, or the
/// cells of an array each `.Uninitialized`, the token after `forget`,
/// spread into its cells for the second; where a full content is asked of a full one, the token
/// cast to it along the proof that the two are the same, which is
/// LUS3002 where decided equality does not prove it
/// (`language/tokens.md`, The address).
pub(crate) fn content_taken(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    mut held: Held,
    position: usize,
    (moves, meeting): (bool, bool),
) -> Stopping<Taken> {
    let wanted = asked.arguments[position];
    let mut has = argument_of(check, held.type_, position)?;
    let free = holds_free(check, &held)?;
    // An array asked as its cells each `.Uninitialized`, `[.Uninitialized;
    // n]` as the content asked reads where the step stands, is asked
    // empty (`language/memory.md`, Arrays): a content of class `free` is
    // forgotten first, and then spread into its cells as below
    // (Forgetting).
    if moves
        && free
        && !empty_as_it_stands(&mut check.asking(), has)?
        && cells_asked_empty(&mut check.asking(), held.type_, wanted)?
    {
        held = forgotten(check, node, held, moves)?;
        has = argument_of(check, held.type_, position)?;
    }
    // An array held empty whole, asked as its cells, `.Initialized` of
    // an array whatever its cells, is spread into them first: the one
    // state spelled as its cells (`sliced.rs`, `spread`). Each content is
    // read as it stands, so no part of a loop's head is kept for it.
    if moves
        && empty_as_it_stands(&mut check.asking(), has)?
        && matches!(
            luminus_checker_asking::heads::content_value(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                wanted,
            )?,
            Some(Some(_))
        )
        && let Some(spread) = crate::moves::sliced::spread_whole(check, node, &held)?
    {
        held = spread;
        has = argument_of(check, held.type_, position)?;
    }
    if is_open(&mut check.asking(), wanted)? {
        return Ok(Taken::Held(held));
    }
    // A cell of class `free` asked empty is forgotten whatever it holds, so
    // nothing reads what it holds: a part of a loop's head there is not
    // kept (`language/values.md`, The carried type: a step that takes a
    // value apart keeps what it reads, and a forget takes nothing apart).
    // A cell of another class is empty only where it holds nothing, which
    // is read where the step stands.
    if free && empty_as_it_stands(&mut check.asking(), wanted)? {
        return Ok(Taken::Held(
            match empty_as_it_stands(&mut check.asking(), has)? {
                true => held,
                false => forgotten(check, node, held, moves)?,
            },
        ));
    }
    if check.asking().converts_where_it_stands(wanted, has)? || is_empty(&mut check.asking(), has)?
    {
        return Ok(Taken::Held(held));
    }
    if is_empty(&mut check.asking(), wanted)? {
        // An array whose cells are each empty is gathered, whatever they
        // may hold.
        if moves && let Some(gathered) = crate::moves::sliced::gathered_whole(check, node, &held)? {
            return Ok(gathered);
        }
        return forgotten(check, node, held, moves).map(Taken::Held);
    }
    // A value the call leaves open inside the content is fixed by the
    // token found, which nothing compares.
    let open = match luminus_checker_asking::heads::content_value(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        wanted,
    )? {
        Some(Some(value)) => is_open(&mut check.asking(), value)?,
        _ => false,
    };
    if open {
        return Ok(Taken::Held(held));
    }
    // Where paths meet, a content the same on this path, by decided
    // equality under what the path holds, is kept: the token is cast to
    // it. Any other opens (`language/syntax.md`, Where paths meet, Parts
    // that differ).
    if meeting {
        if moves
            && crate::search::request::same_part(check, node, asked.types[position], has, wanted)?
        {
            return cast_to(check, node, held, asked, &[position]).map(Taken::Held);
        }
        return Ok(Taken::Held(held));
    }
    content_proved(check, node, asked, held, position, has, moves).map(Taken::Held)
}

/// Whether a token is an access to a cell whose content is of class
/// `free`, which a request that asks it empty forgets
/// (`language/memory.md`, Forgetting), as the rules decide the class
/// (`Typing::forgettable`).
pub(crate) fn holds_free(check: &mut Tokens<'_, '_>, held: &Held) -> Stopping<bool> {
    let Some([of, ..]) = check.typing().access_parts(held.type_)? else {
        return Ok(false);
    };
    match check.typing().forgettable(of) {
        Ok(()) => Ok(true),
        Err(luminus_rules::Refusal::Wrong(luminus_rules::Wrong::NotForgettable)) => Ok(false),
        Err(refusal) => Err(refusal.into()),
    }
}

/// A token whose cell holds a value, forgotten to `.Uninitialized`
/// through its former's instance of `Forgettable`
/// (`language/memory.md`, Forgetting): `instance.forget(T, at, content,
/// token)`, where the value is of class `free`, and LUS4006 where it is
/// used once, which is moved out first. The one rule of forgetting, which
/// a request that asks a cell empty and the mend of a record asked empty
/// both ask, the class of the content decided by the rules
/// (`Typing::forgettable`). A token whose former has no instance is not
/// forgotten: LUS4006 too.
pub(crate) fn forgotten(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: Held,
    moves: bool,
) -> Stopping<Held> {
    let Some([of, at, content, _]) = check.typing().access_parts(held.type_)? else {
        return Err(cannot_die(check.checker, node));
    };
    // The rule of forgetting is the rules' (`Typing::forgettable`).
    match check.typing().forgettable(of) {
        Ok(()) => {}
        Err(luminus_rules::Refusal::Wrong(luminus_rules::Wrong::NotForgettable)) => {
            return Err(cannot_die(check.checker, node));
        }
        Err(refusal) => return Err(refusal.into()),
    }
    if !moves {
        return Err(no_room(check.checker, node));
    }
    let instance = match read(&mut check.asking(), held.type_)? {
        Some(asked) => instance_of(
            &mut check.asking(),
            Role::Forgettable,
            &asked,
            Applied::Nothing,
        )?,
        None => None,
    };
    let Some(instance) = instance else {
        return Err(cannot_die(check.checker, node));
    };
    let of = value_operand(check, node, of)?;
    let at = value_operand(check, node, at)?;
    let content = value_operand(check, node, content)?;
    let token = token_operand(check, node, &held)?;
    let made = moved_through(
        check,
        node,
        &instance,
        "forget",
        vec![
            ("T", of),
            ("at", at),
            ("content", content),
            ("token", token),
        ],
        1,
    )?;
    held_local(&mut check.checker.rules, made[0])
}

/// LUS4006: an empty cell is asked of one whose value is used once.
fn cannot_die(check: &mut Checker<'_>, node: Node) -> Stop {
    check.error_found_by(
        Code::CellCannotDie,
        "memory.md",
        at_node(node),
        Message::new(
            "an empty cell is asked, and the cell holds a value used once: move it out first",
        ),
    )
}

/// A full content asked of a token that holds another: the token cast to
/// it where decided equality proves the two the same, and LUS3002 where
/// it does not.
fn content_proved(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    held: Held,
    position: usize,
    has: Value,
    moves: bool,
) -> Stopping<Held> {
    let wanted = asked.arguments[position];
    match same_argument(check, node, asked.types[position], has, wanted, false)? {
        Same::Converts => Ok(held),
        Same::Proved(_) if moves => cast_to(check, node, held, asked, &[position]),
        Same::Proved(_) => Err(no_room(check.checker, node)),
        Same::Stopped(spent) => Err(budget(check.checker, node, spent)),
        Same::Apart | Same::Doubt(_) => {
            Err(content_differs(check.checker, node, wanted, has, &held))
        }
    }
}

/// Whether a content is `.Uninitialized` as it stands, a part of a
/// loop's head not read (`Check::content_value`).
pub(crate) fn empty_as_it_stands(check: &mut Asking<'_, '_>, content: Value) -> Stopping<bool> {
    Ok(matches!(
        luminus_checker_asking::heads::content_value(
            check,
            luminus_checker_asking::shapes::Stands::AsItStands,
            content
        )?,
        Some(None)
    ))
}

/// Whether a content asked of a token of an array is its cells each
/// `.Uninitialized`, `[.Uninitialized; n]` by computation: the one state
/// spelled as its cells, which the whole access takes as empty
/// (`language/memory.md`, Arrays). Read by conversion where the step
/// stands; false for a token of no array.
fn cells_asked_empty(check: &mut Asking<'_, '_>, token: Value, content: Value) -> Stopping<bool> {
    let Some([of, ..]) = check.typing().access_parts(token)? else {
        return Ok(false);
    };
    let Some(shape) = luminus_checker_asking::library::array_type(&mut check.checker.rules, of)?
    else {
        return Ok(false);
    };
    let Some(Some(asked)) = luminus_checker_asking::heads::content_value(
        check,
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        content,
    )?
    else {
        return Ok(false);
    };
    // Where the run plays no `replicate`, no content is written
    // `[.Uninitialized; n]`.
    let Some(replicate) = check.checker.members.offered(Role::Replicate) else {
        return Ok(false);
    };
    let empty =
        luminus_checker_asking::library::empty_cells(check, shape.held, shape.length, replicate)?;
    check.converts_where_it_stands(asked, empty)
}

/// Whether a content is `.Uninitialized` where the step stands
/// (`Check::content_value`).
fn is_empty(check: &mut Asking<'_, '_>, content: Value) -> Stopping<bool> {
    Ok(matches!(
        luminus_checker_asking::heads::content_value(
            check,
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            content
        )?,
        Some(None)
    ))
}

/// What the address of a request points to: `T` of its `Pointer(T)`.
pub(crate) fn pointed(check: &mut Asking<'_, '_>, asked: &Asked) -> Stopping<Option<Value>> {
    let Some(at) = asked.roles.address else {
        return Ok(None);
    };
    let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::WhereTheStepStands,
        asked.types[at],
    )?
    else {
        return Ok(None);
    };
    Ok(Some(
        check.checker.rules.converting().argument_at(arguments, 0)?,
    ))
}

/// A token as a part, walked where it is asked: the local and the fields
/// read of it.
pub fn written(check: &mut Tokens<'_, '_>, held: &Held) -> Stopping<Typed> {
    if let Some(part) = crate::in_front::through(check, held.local, &held.path, held.type_)? {
        return Ok(part);
    }
    let subjects: Vec<luminus_rules::Subject> = held
        .path
        .iter()
        .map(|_| check.checker.rules.counting().subject())
        .collect();
    let mut part = check.typing().variable(Fresh::NEW, held.local)?;
    for (&field, subject) in held.path.iter().zip(subjects.into_iter().rev()) {
        let whole = crate::call::checked::inferred_here(&mut check.checker.rules, part)?;
        part = check
            .typing()
            .projection(Fresh::NEW, whole, &subject, field)?;
    }
    Ok(part)
}

/// A token as the operand of a move.
pub(crate) fn token_operand(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
) -> Stopping<Operand> {
    let part = token_walked(check, held)?;
    Ok(Operand::Walked { node, part })
}

/// A token walked apart, so that its use stands where the statement in
/// front that takes it does, as a move takes its tokens.
pub(crate) fn token_walked(check: &mut Tokens<'_, '_>, held: &Held) -> Stopping<Typed> {
    let held = held.clone();
    luminus_rules::Typing::part_apart(check, |check| written(check, &held))
}

/// A value as the operand of a move, written back and counted where the
/// rule that takes it places it (`Check::written_operand`). A function or a
/// tuple has no type of its own, so it is written back where the binder
/// that takes it stands, at the binder's type (`Operand::Value`).
// tidy(as_it_stands): a function or a tuple is an operand as it is; any other value, an unknown
// among them, is walked as a part
pub fn value_operand(check: &mut Tokens<'_, '_>, node: Node, value: Value) -> Stopping<Operand> {
    // A function or a tuple is an operand as it is; any other value, an
    // unknown among them, is walked as a part.
    let forced = check
        .checker
        .rules
        .converting()
        .force(value)?
        .as_it_stands();
    if forced.function().is_some() || forced.tuple().is_some() {
        return Ok(Operand::Value { node, value });
    }
    let part = luminus_rules::Typing::part_apart(check, |check| {
        Ok::<_, Stop>(check.checker.rules.writing().written_operand(value, None)?)
    })?;
    Ok(Operand::Walked { node, part })
}

/// A local a move gave, as a token in hand.
pub(crate) fn held_local(check: &mut luminus_rules::Check<'_>, local: Local) -> Stopping<Held> {
    let type_ = check.local_type(local);
    Ok(Held {
        local,
        path: Vec::new(),
        type_,
    })
}

/// A move through an instance: the instance applied to the arguments it
/// is given, its premises left out, projected to the field of its trait
/// named `field` and called on `operands`, bound in front of the
/// statement and opened into `count` names with none written.
// tidy(decides write_in_front): a move of the search through an instance: the instance, then the
// call of its field, each a statement in front walked where the statement in work began
pub(crate) fn moved_through<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    instance: &Instance<'s>,
    field: &str,
    operands: Vec<(&'static str, Operand)>,
    count: usize,
) -> Stopping<Vec<Local>> {
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Err(no_room(check.checker, node));
    };
    // An instance that is a function is applied in a statement of its
    // own in front, a tracked call that gives a new value; one that is a
    // value, as a record of the table, is read where the move stands.
    // The move is then a call through its field.
    let bound = match (&instance.of, instance.arguments.is_empty()) {
        (InstanceOf::Member(..), true) => None,
        _ => {
            let mut given = Vec::with_capacity(instance.arguments.len());
            for &argument in &instance.arguments {
                given.push((None, value_operand(check, node, argument)?));
            }
            let bound = crate::in_front::write_in_front(
                check,
                statement.clone(),
                given,
                |check, given| {
                    let began = check.checker.rules.counting().began();
                    let applied = crate::call::called::call_written(
                        check,
                        node,
                        |check| instance_mentioned(check, instance),
                        given,
                        &mut crate::call::called::no_entry,
                    )?;
                    crate::in_front::opened(check, node, began, applied, 1)
                },
            )?;
            match bound.as_deref() {
                Some(&[bound]) => Some(bound),
                _ => return Err(no_room(check.checker, node)),
            }
        }
    };
    let operands: Vec<(Option<&'static str>, Operand)> = operands
        .into_iter()
        .map(|(name, operand)| (Some(name), operand))
        .collect();
    let made = crate::in_front::write_in_front(check, statement, operands, |check, operands| {
        let began = check.checker.rules.counting().began();
        // The call and its field are announced before the instance is
        // written, as the walk announces a call and a field before it
        // walks the callee: the instance is used as a callee, which a
        // tracked function holds `ghost` and calls all the same.
        let call = crate::call::called::call_written(
            check,
            node,
            |check| {
                let found = crate::call::checked::field_found_written(
                    check,
                    |check| match bound {
                        Some(bound) => Ok(check.typing().variable(Fresh::NEW, bound)?),
                        None => instance_mentioned(check, instance),
                    },
                    |check, applied| {
                        let index = luminus_checker_goals::decisions::field_index(
                            check.searching().checker,
                            applied.type_(),
                            field,
                        )?;
                        Ok(index.map(|index| index as u32))
                    },
                )?;
                match found {
                    crate::call::checked::FieldFound::Read(read) => Ok(read),
                    crate::call::checked::FieldFound::NoField(_) => {
                        Err(luminus_rules::Wrong::malformed().into())
                    }
                }
            },
            operands,
            &mut crate::call::called::no_entry,
        )?;
        crate::in_front::opened(check, node, began, call, count)
    })?;
    match made {
        Some(made) => Ok(made),
        None => Err(no_room(check.checker, node)),
    }
}

/// The instance as a part: the member's mention, or the field of the
/// record it is.
/// The type a move of an instance asks of its binder after `given`, the
/// values of the binders before it, read off the type of its field and
/// written nowhere: what a move states of a token, as its type writes it.
/// None where the instance has no such field.
pub(crate) fn move_binder<'s>(
    check: &mut Tokens<'_, 's>,
    instance: &Instance<'s>,
    field: &str,
    given: &[Value],
) -> Stopping<Option<Value>> {
    let mut found = true;
    let function = luminus_checker_state::holder::HoldsChecker::computed_value(
        check,
        |check: &mut Tokens<'_, 's>| {
            // The field is announced before the instance is written.
            let written = crate::call::checked::field_found_written(
                check,
                |check| {
                    let applied = instance_mentioned(check, instance)?;
                    if instance.arguments.is_empty() {
                        return Ok(applied);
                    }
                    let callee = check.typing().value(&applied)?;
                    check.typing().given_up(applied);
                    let (value, _) = luminus_checker_asking::unify::applied(
                        &mut check.asking(),
                        luminus_rules::Callee::Value(callee),
                        &instance.arguments,
                    )?;
                    Ok(check.checker.rules.writing().written_typed(value)?)
                },
                |check, applied| {
                    let index = luminus_checker_goals::decisions::field_index(
                        check.searching().checker,
                        applied.type_(),
                        field,
                    )?;
                    Ok(index.map(|index| index as u32))
                },
            )?;
            Ok::<_, Stop>(match written {
                crate::call::checked::FieldFound::Read(read) => read,
                crate::call::checked::FieldFound::NoField(applied) => {
                    found = false;
                    applied
                }
            })
        },
    )?;
    if !found {
        return Ok(None);
    }
    let Some(type_) = check.typing().type_of_value(function)? else {
        return Ok(None);
    };
    let mut telescope = check.checker.rules.converting().telescope(type_)?;
    for &value in given {
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, value)?;
    }
    Ok(Some(
        check.checker.rules.converting().parameter(&telescope)?,
    ))
}

pub fn instance_mentioned<'s>(
    check: &mut Tokens<'_, 's>,
    instance: &Instance<'s>,
) -> Stopping<Typed> {
    match instance.of {
        InstanceOf::Member(block, member) => {
            luminus_checker_state::resolve::member(check.checker, block, member)
        }
        InstanceOf::Field(record, field) => crate::call::checked::field_written(
            check,
            |check| Ok(check.checker.rules.writing().written_typed(record)?),
            field,
        ),
    }
}

/// LUS4019 where a token holds less than the part asked: the token, the
/// part it holds and the part asked, with a note where each part of a
/// token at the same address that a use spent went
/// (`language/tokens.md`, What a request takes).
#[expect(
    clippy::disallowed_methods,
    reason = "the words of a message: what waits is not named"
)]
// tidy(drops_error): the words of a message: a part not worded where it waits is `_`
fn part_short(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Asked,
    address: Option<Value>,
    held: &Held,
    position: usize,
) -> Stop {
    let wanted = luminus_checker_report::printer::printed(check.checker, asked.arguments[position]);
    let has = match argument_of(check, held.type_, position) {
        Ok(has) => luminus_checker_report::printer::printed(check.checker, has),
        Err(_) => "_".to_owned(),
    };
    // A token a move made has no name: its type names it.
    let token = match named(check.checker, held) {
        unnamed if unnamed == "`_`" => {
            format!(
                "the token `{}`",
                luminus_checker_report::printer::printed(check.checker, held.type_)
            )
        }
        token => token,
    };
    let message = Message::new("part {asked} is asked, and {token} holds part {held}")
        .with("asked", Named::Text(wanted))
        .with("token", Named::Text(token))
        .with("held", Named::Text(has));
    let mut diagnostic = luminus_diagnostics::Diagnostic::new(
        Code::AccessNotWhole,
        check.checker.here.place(at_node(node)),
        message,
    )
    .found_by("tokens.md#the-search-for-tokens");
    let spent = match address {
        Some(address) => at_class(check, asked.key(), address),
        None => candidates(check, asked.key()),
    }
    .map_or_else(|_| Vec::new(), |(_, spent)| spent);
    for (went, place) in spent {
        let Some(place) = place else {
            continue;
        };
        let part = match argument_of(check, went.type_, position) {
            Ok(part) => luminus_checker_report::printer::printed(check.checker, part),
            Err(_) => continue,
        };
        diagnostic = diagnostic.with_note(
            place,
            Message::new("part {part} went here").with("part", Named::Text(part)),
        );
    }
    check.checker.said.say(diagnostic);
    Stop::Reported
}

pub(crate) mod cases;
pub(crate) mod divided;
pub mod frozen;
pub mod mend;
pub(crate) mod reinterpreted;
pub(crate) mod sliced;
