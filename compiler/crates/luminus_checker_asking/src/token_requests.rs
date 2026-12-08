//! What a request of the search for tokens reads (`luminus_checker_tokens`, `request.rs`):
//! the head of a type asked (`headed`, `read`), whether a request is
//! still open (`is_open`), whether a token matches it
//! (`matching`, `matched`, `matched_all`, `compared`), and the address a
//! request names (`address_of`). The askers reads them, so they
//! stand below the search.
//!
//! Time: O(the arguments of the head) for each reading, each compared as
//! it stands.

use crate::view::Asking;
use luminus_checker_state::checker::Stopping;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::terms::Unknown;
use luminus_rules::{Local, Shape, Value};

/// Reads the head of a token type (`Head`): a former called, a variable,
/// or a spine that does not reduce, of projections, calls, and a `match`
/// or a statement that waits on a variable, its last call taken off as
/// the arguments; a type that opens to such a `match` through a call of
/// a definition is read at that call (`definition_called`,
/// `language/tokens.md`, The search). None for a type with no head: a
/// `match` written in the type whose scrutinee is open, which the request
/// waits on, and a type that may convert with one of another head
/// (`unify.rs`, `head_of`). No unknown reaches it: one is a fault.
/// O(the spine).
// tidy(decides shape): the search reads the type a request asks by every head
pub fn headed(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<Headed>> {
    use luminus_rules::{EliminationShape, HeadShape};
    let read = check
        .checker
        .rules
        .converting()
        .weak_head(type_)?
        .as_it_stands_or_fault()?;
    if matches!(
        check.checker.rules.converting().known_head_of(read),
        Some(
            luminus_rules::terms::Known::Equal { .. }
                | luminus_rules::terms::Known::Unit
                | luminus_rules::terms::Known::Empty
        )
    ) {
        return Ok(None);
    }
    let weak = check.checker.rules.converting().weak_head(type_)?;
    let (shape, forced) = check.typing().shape(weak)?;
    let neutral = match shape {
        Shape::Rigid(of, arguments) => {
            return Ok(Some(Headed {
                head: Head::former(of.block, of.member),
                function: None,
                arguments,
                forced,
            }));
        }
        Shape::Local(local) => {
            return Ok(Some(Headed {
                head: Head::Spine {
                    root: Rooted::Local(local),
                    fields: Vec::new(),
                },
                function: Some(forced),
                arguments: None,
                forced,
            }));
        }
        Shape::Neutral(neutral) => neutral,
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Tuple(_)
        | Shape::Constructed(..)
        | Shape::Unknown { .. }
        | Shape::Literal(_) => return Ok(None),
    };
    let shape = check.typing().neutral(neutral);
    // A call of a definition that does not unfold is the former of a type.
    if let (Some(of), Some(arguments), None) = (
        shape.head.definition(),
        shape.elimination.and_then(EliminationShape::arguments),
        shape.of,
    ) {
        return Ok(Some(Headed {
            head: Head::former(of.block, of.member),
            function: None,
            arguments: Some(arguments),
            forced,
        }));
    }
    let root = match shape.head {
        HeadShape::Local(local) => Rooted::Local(local),
        HeadShape::Definition(of) => Rooted::member(of.block, of.member),
        HeadShape::Member(member) => match check.typing().shape(member)? {
            (Shape::Rigid(of, _), _) => Rooted::member(of.block, of.member),
            _ => return Ok(None),
        },
        HeadShape::Unknown { .. }
        | HeadShape::Cast { .. }
        | HeadShape::Unopened(_)
        | HeadShape::Ap { .. }
        | HeadShape::Join { .. }
        | HeadShape::Decided(_) => return Ok(None),
    };
    // The value under the last call, and the spine below it.
    let (function, arguments, mut below) = match shape.elimination {
        Some(EliminationShape::Apply(arguments)) => {
            let function = match (shape.of, shape.head) {
                (Some(of), _) => Value::neutral(of),
                (None, HeadShape::Local(local)) => Value::local(local),
                (None, HeadShape::Member(member)) => member,
                _ => return Ok(None),
            };
            (function, Some(arguments), shape.of)
        }
        _ => (forced, None, Some(neutral)),
    };
    // A projection is a step of the key; a call or a case that waits on
    // what is below it is no part of it, and is compared by conversion of
    // `function`. A case waits on its scrutinee: where that is open, the
    // request waits for it.
    let mut fields = Vec::new();
    while let Some(at) = below {
        let step = check.typing().neutral(at);
        match step.elimination {
            Some(EliminationShape::Project(field)) => fields.push(field),
            Some(EliminationShape::Case(..)) => {
                if let Some(called) = definition_called(check, type_)? {
                    return Ok(Some(called));
                }
                let scrutinee = match (step.of, root) {
                    (Some(of), _) => Some(Value::neutral(of)),
                    (None, Rooted::Local(local)) => Some(Value::local(local)),
                    (None, Rooted::Member(_)) => None,
                };
                if let Some(scrutinee) = scrutinee
                    && is_open(check, scrutinee)?
                {
                    return Ok(None);
                }
            }
            _ => {}
        }
        below = step.of;
    }
    fields.reverse();
    Ok(Some(Headed {
        head: Head::Spine { root, fields },
        function: Some(function),
        arguments,
        forced,
    }))
}

/// The call of a definition a type stuck on a `match` or a statement is
/// read as, `May(waits, thread)`: the last call of a definition met as
/// the type opens a step at a time (`read_goal_head`), the head of its
/// request with the call's arguments, so an argument it leaves open is
/// matched as any other (`matching`). This is how Lean keys a type in its
/// discrimination trees: by the constant at its head under reducible
/// unfolding, then `isDefEq`. None for a `match` written in the type
/// itself. O(the steps of the head).
fn definition_called(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<Headed>> {
    use luminus_checker_state::holder::HoldsChecker as _;
    let mut last = None;
    check.read_goal_head(
        type_,
        &mut |_, _| Ok::<_, luminus_checker_state::checker::Stop>(None),
        &mut |check, met| {
            if called(check, met)?.is_some() {
                last = Some(met);
            }
            Ok(None::<()>)
        },
    )?;
    let Some(met) = last else {
        return Ok(None);
    };
    let Some((of, arguments)) = called(check, met)? else {
        return Ok(None);
    };
    Ok(Some(Headed {
        head: Head::Former(of),
        function: None,
        arguments: Some(arguments),
        forced: check.checker.rules.converting().force(met)?,
    }))
}

/// A value that is a definition called, `F(a, b)`, as it stands
/// (`roles::called`): the key of the definition and the arguments.
/// O(1).
// tidy(decides roles_called): the definition a token type that waits on a `match` is a call of as
// it stands, the key of its request
fn called(
    check: &mut Asking<'_, '_>,
    value: Value,
) -> Stopping<Option<(luminus_names::names::Key, luminus_rules::Arguments)>> {
    let Some(neutral) = crate::shapes::stuck(check, crate::shapes::Stands::AsItStands, value)?
    else {
        return Ok(None);
    };
    Ok(
        luminus_checker_state::roles::called(&check.checker.rules, neutral)
            .map(|(block, member, arguments)| (member_key(block, member), arguments)),
    )
}

/// A token type read by its head and its arguments, with the role of each
/// the search reads; none where the type is not known yet to have a head.
/// The roles are read off the type of the head, a former's declared type
/// or the type of the value of a spine, `A.Owned`, whose binders say the
/// same as a former's, at the request's arguments (`language/tokens.md`,
/// The address): a binder `x: T` at `T = Pointer(u64)` is an address. A
/// binder whose type waits on an unknown has its role once the unknown is
/// fixed, so where its argument is fixed the request waits on it; an
/// argument the request leaves open chooses nothing, and has no role.
// tidy(as_it_stands): the roles of the binders of the head of a token type, each as it stands at
// the arguments: a type that waits on an unknown waits (`waits_on`) where its argument is fixed,
// and a variable's type has no role under any value
// tidy(decides type_of_waiting): the type of a function called
pub fn read(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<Asked>> {
    let Some(Headed {
        head,
        function,
        arguments,
        forced,
    }) = headed(check, type_)?
    else {
        return Ok(None);
    };
    let mut values = Vec::new();
    if let Some(arguments) = arguments {
        for position in 0..arguments.count() {
            values.push(
                check
                    .checker
                    .rules
                    .converting()
                    .argument_at(arguments, position)?,
            );
        }
    }
    let mut roles = Roles::default();
    let mut types = Vec::with_capacity(values.len());
    if values.is_empty() {
        return Ok(Some(Asked {
            head,
            function,
            arguments: values,
            roles,
            types,
        }));
    }
    let declared = match function {
        None => check.checker.rules.writing().head_type(forced)?,
        Some(function) => check.checker.rules.converting().type_of_waiting(function)?,
    };
    let Some(declared) = declared else {
        return Ok(None);
    };
    let mut telescope = check.checker.rules.converting().telescope(declared)?;
    for (position, &value) in values.iter().enumerate() {
        if telescope.given() >= telescope.count() {
            return Ok(None);
        }
        let binder = check.checker.rules.converting().parameter(&telescope)?;
        // A type that waits gives the binder its role once it is fixed: an
        // argument fixed waits for it, and one left open chooses nothing.
        if let Some(on) = check.checker.rules.converting().waits_on(binder)?
            && !is_open(check, value)?
        {
            return Err(luminus_checker_state::checker::waits(on));
        }
        // Each read by what the rules know the binder's type to be.
        use luminus_rules::terms::{Known, Memory};
        // The roles of the search's request, read as the binder stands.
        let read = check
            .checker
            .rules
            .converting()
            .weak_head(binder)?
            .as_it_stands();
        match check.checker.rules.converting().known_head_of(read) {
            Some(Known::Former {
                memory: Some(Memory::Pointer),
                ..
            }) if roles.address.is_none() => roles.address = Some(position),
            Some(Known::Part) if roles.part.is_none() => roles.part = Some(position),
            Some(Known::Content) if roles.content.is_none() => roles.content = Some(position),
            _ => {}
        }
        types.push(binder);
        crate::unify::give_fitted(check, &mut telescope, value)?;
    }
    Ok(Some(Asked {
        head,
        function,
        arguments: values,
        roles,
        types,
    }))
}

/// Whether an argument of a request is open, wholly or in part: it holds
/// an unknown a reading reads (`Check::unknown_read`), or a binder of its
/// call given last stands in it, as `.Initialized(v)` with `v` given last,
/// which the token found fixes. An unknown of a type of one value left
/// open, as the proof `fits` of `retype(U = u16, at = a)`, fixes nothing:
/// two values of such a type are one. The binders
/// given last are those `given_last_in` finds. O(the unknowns held, and
/// the nodes of the argument down to what stands for a binder).
pub fn is_open(check: &mut Asking<'_, '_>, value: Value) -> Stopping<bool> {
    if check
        .checker
        .rules
        .converting()
        .unknown_read(value, &[])?
        .is_some()
    {
        return Ok(true);
    }
    let mut last = Vec::new();
    crate::token_requests::given_last_in(check, value, &mut last)?;
    Ok(!last.is_empty())
}

/// Matches an argument a request leaves open, wholly or in part, with the
/// candidate's (`language/tokens.md`, The search): the argument is a
/// pattern whose variables are the binders its call gives last and the
/// unknowns in it. A variable met first matches anything, and met again
/// what converts with what it matched first; a former or a constructor is
/// matched argument by argument, and one of them does not match another
/// head that nothing opens later, nor does a tuple type; a tuple and a tuple type field by field; a part that holds nothing open is
/// compared by conversion, and two closed values that differ do not
/// match. Anything else is in doubt: a call that does not reduce met with
/// another head, or an unknown that a later solution may open.
///
/// This is first-order matching modulo conversion, VeriFast's matching of
/// a `?x` against a heap chunk, which is decidable and has one answer: the
/// unknowns are those of Miller's patterns applied to nothing, and the
/// candidate holds none of the request's. The search only chooses by it:
/// the unifier fixes the values where the token found is written at its
/// binder (`unify.rs`). An equation in doubt waits for its unknown, as
/// Agda postpones one; first-order approximation, which Lean and Rocq try
/// beyond the pattern, may pick a solution that is not the only one, and
/// the search never guesses. The search chooses where it stands, so the
/// candidate is read there (`heads::where_it_stands`). O(the nodes of the
/// argument).
pub fn matching(
    check: &mut Asking<'_, '_>,
    asked: Value,
    theirs: Value,
    bound: &mut Bound,
) -> Stopping<Matched> {
    let before = bound.len();
    crate::heads::where_it_stands(check, |check| {
        bound.truncate(before);
        matched(check, asked, theirs, bound)
    })
}

/// `matching`, read as it stands.
// tidy(decides shape): the search compares a candidate with a request by every head
fn matched(
    check: &mut Asking<'_, '_>,
    asked: Value,
    theirs: Value,
    bound: &mut Bound,
) -> Stopping<Matched> {
    let asked = check.checker.rules.converting().force(asked)?;
    let variable = match check.typing().shape(asked)? {
        (Shape::Unknown { unknown, .. }, _) => Some(Variable::Unknown(unknown)),
        (Shape::Local(local), _) if crate::token_requests::stands_for_last(check.asking, asked) => {
            Some(Variable::Last(local))
        }
        _ => None,
    };
    if let Some(variable) = variable {
        let Some(&(_, first)) = bound.iter().find(|(met, _)| *met == variable) else {
            bound.push((variable, theirs));
            return Ok(Matched::Yes);
        };
        return compared(check, first, theirs);
    }
    if !is_open(check, asked)? {
        return compared(check, asked, theirs);
    }
    let theirs = check.checker.rules.converting().weak_head(theirs)?;
    let (asked_shape, _) = check.typing().shape(asked)?;
    let (theirs_shape, _) = check.typing().shape(theirs)?;
    let applied = (
        applied_data(&mut check.checker.rules, asked_shape, asked)?,
        applied_data(&mut check.checker.rules, theirs_shape, theirs)?,
    );
    match ((asked_shape, applied.0), (theirs_shape, applied.1)) {
        ((_, Some((one, ones, one_data))), (_, Some((other, others, other_data)))) => {
            let same = crate::shapes::same_member(&one, &other);
            if !same {
                // A former or a constructor asked is never another head,
                // and neither is a call that nothing opens later.
                let settled = other_data
                    || check
                        .checker
                        .rules
                        .converting()
                        .unknown_read(theirs, &[])?
                        .is_none();
                return Ok(if one_data && settled {
                    Matched::No
                } else {
                    Matched::Doubt
                });
            }
            match (ones, others) {
                (Some(ones), Some(others)) if ones.count() == others.count() => {
                    matched_all(check, ones, others, bound)
                }
                _ => Ok(Matched::Doubt),
            }
        }
        ((Shape::Tuple(ones), _), (Shape::Tuple(others), _)) if ones.count() == others.count() => {
            matched_all(check, ones, others, bound)
        }
        ((Shape::TupleType, _), (Shape::TupleType, _)) => {
            matched_tuple_types(check, asked, theirs, bound)
        }
        // A tuple type is never a declared former or a call that nothing
        // opens later.
        ((Shape::TupleType, _), (_, Some((_, _, other_data))))
            if other_data
                || check
                    .checker
                    .rules
                    .converting()
                    .unknown_read(theirs, &[])?
                    .is_none() =>
        {
            Ok(Matched::No)
        }
        ((_, Some((_, _, one_data))), (Shape::TupleType, _)) if one_data => Ok(Matched::No),
        // A `match` that waits, every branch of which has another former
        // than the one asked, has another at every value of what it waits
        // on (`language/tokens.md`, The search).
        ((Shape::Rigid(..), Some((_, _, true))), (Shape::Neutral(_), _))
            if check
                .checker
                .rules
                .converting()
                .another_former(theirs, asked)? =>
        {
            Ok(Matched::No)
        }
        _ => Ok(Matched::Doubt),
    }
}

/// A member applied with its arguments, and whether it is a former or a
/// constructor: a constructor is read off its shape, and a former is told
/// from a declared member by its declaration (`data_member`). None for
/// any other shape.
fn applied_data<'s>(
    check: &mut luminus_rules::Check<'s>,
    shape: Shape<'s>,
    value: Value,
) -> Stopping<
    Option<(
        luminus_rules::Mentioned<'s>,
        Option<luminus_rules::Arguments>,
        bool,
    )>,
> {
    Ok(match shape {
        Shape::Constructed(mentioned, node) => {
            Some((mentioned, node.as_member().arguments(), true))
        }
        Shape::Rigid(mentioned, arguments) => {
            let data = data_member(&mut *check, &mentioned, value)?;
            Some((mentioned, arguments, data))
        }
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Tuple(_)
        | Shape::Local(_)
        | Shape::Unknown { .. }
        | Shape::Neutral(_)
        | Shape::Literal(_) => None,
    })
}

/// Two tuple types matched field by field, each field's type under a
/// variable of its own type for each field before it, so a field whose
/// type names one before it is in doubt where it is not closed: no where
/// the counts differ or a field is no, else in doubt where one is. O(the
/// fields, each matched).
fn matched_tuple_types(
    check: &mut Asking<'_, '_>,
    asked: Value,
    theirs: Value,
    bound: &mut Bound,
) -> Stopping<Matched> {
    let mut ones = check.typing().open(asked)?;
    let mut others = check.typing().open(theirs)?;
    if ones.count() != others.count() {
        return Ok(Matched::No);
    }
    let mut answer = Matched::Yes;
    while ones.given() < ones.count() {
        let one = check.checker.rules.converting().parameter(&ones)?;
        let other = check.checker.rules.converting().parameter(&others)?;
        match check.nested(|check| matched(check, one, other, bound))? {
            Matched::No => return Ok(Matched::No),
            Matched::Doubt => answer = Matched::Doubt,
            Matched::Yes => {}
        }
        check.checker.rules.converting().bind(&mut ones)?;
        check.checker.rules.converting().bind(&mut others)?;
    }
    Ok(answer)
}

/// The arguments of two calls of one member, or the fields of two tuples,
/// matched in order: no where one is no, else in doubt where one is.
fn matched_all(
    check: &mut Asking<'_, '_>,
    ones: luminus_rules::Arguments,
    others: luminus_rules::Arguments,
    bound: &mut Bound,
) -> Stopping<Matched> {
    let mut answer = Matched::Yes;
    for position in 0..ones.count() {
        let one = check
            .checker
            .rules
            .converting()
            .argument_at(ones, position)?;
        let other = check
            .checker
            .rules
            .converting()
            .argument_at(others, position)?;
        match check.nested(|check| matched(check, one, other, bound))? {
            Matched::No => return Ok(Matched::No),
            Matched::Doubt => answer = Matched::Doubt,
            Matched::Yes => {}
        }
    }
    Ok(answer)
}

/// Two values a pattern compares, by conversion: two closed values that
/// compute to a form and differ cannot be one.
fn compared(check: &mut Asking<'_, '_>, one: Value, other: Value) -> Stopping<Matched> {
    Ok(if check.converts_where_it_stands(one, other)? {
        Matched::Yes
    } else if computed(check, one)? && computed(check, other)? {
        Matched::No
    } else {
        Matched::Doubt
    })
}

/// Whether a member is a former or a constructor: two calls of two such
/// are never one. A former is a `type` or a declared former, an
/// `external` that gives a sort (`language/theory.md`, A declared
/// former; `language/tokens.md`, The search: "A candidate whose argument
/// has another former [...] does not answer").
fn data_member(
    check: &mut luminus_rules::Check<'_>,
    mentioned: &luminus_rules::Mentioned<'_>,
    value: Value,
) -> Stopping<bool> {
    use luminus_rules::terms::Read as _;
    let declaration = match mentioned.block {
        Some(block) => block.declaration(mentioned.member),
        None => check.writer().declaration(mentioned.member),
    };
    match declaration {
        Some(luminus_rules::terms::Declaration::External { .. }) => gives_a_sort(check, value),
        Some(declaration) => Ok(matches!(
            declaration.giving(),
            luminus_rules::terms::Giving::Data
        )),
        None => Ok(false),
    }
}

/// Whether the head of a call gives a sort: its declared type, read by
/// conversion through each binder of its function types, ends in a sort,
/// however the declaration writes it. O(the binders).
fn gives_a_sort(check: &mut luminus_rules::Check<'_>, value: Value) -> Stopping<bool> {
    let forced = check.converting().force(value)?;
    let Some(mut type_) = check.writing().head_type(forced)? else {
        return Ok(false);
    };
    while check
        .converting()
        .settled_head(type_)?
        .function_type()
        .is_some()
    {
        let mut telescope = check.converting().telescope(type_)?;
        while telescope.given() < telescope.count() {
            check.converting().bind(&mut telescope)?;
        }
        type_ = check.converting().result(&telescope)?;
    }
    Ok(check
        .converting()
        .settled_head(type_)?
        .sort_parts()
        .is_some())
}

/// The address of a token type, where its former has one.
pub fn address_of(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<Value>> {
    let Some(asked) = read(check, type_)? else {
        return Ok(None);
    };
    Ok(asked.roles.address.map(|at| asked.arguments[at]))
}

/// Whether a value is closed and computes to a form at its head.
pub fn computed(check: &mut Asking<'_, '_>, value: Value) -> Stopping<bool> {
    Ok(check.checker.rules.converting().is_closed(value)?
        && check
            .checker
            .rules
            .converting()
            .settled_head(value)?
            .neutral()
            .is_none())
}

/// What a request is answered by, and the tokens of the scope are kept
/// by: the head their type reduces to (`language/tokens.md`, The search).
/// A declared former, or the former of a `type`, is its member. Any other
/// head is a value that does not reduce, a variable `P` or a spine of
/// projections, calls and a `match` or a statement that waits, such as
/// `A.Owned`, kept by the local or the member with no body it starts
/// from and the fields projected on the way. Two spines of one key are
/// one head where their values convert, which the search asks of each
/// candidate (`request.rs`, `same_head`): a call inside a spine,
/// `F(x).Owned`, and a `match`, are no part of its key.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Head {
    /// The former's key: the address of its block, zero for the block in
    /// work, and its member, as the table of instances keys it.
    Former(luminus_names::names::Key),
    Spine {
        root: Rooted,
        fields: Vec<u32>,
    },
}

/// What a spine that does not reduce starts from.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Rooted {
    Local(Local),
    Member(luminus_names::names::Key),
}

/// The key of a member of a block: the address of the block, zero for the
/// block in work, and the member.
fn member_key(
    block: Option<&std::sync::Arc<luminus_rules::terms::Block>>,
    member: luminus_rules::terms::Member,
) -> luminus_names::names::Key {
    (
        luminus_checker_state::checker::address(block).unwrap_or(0),
        member,
    )
}

impl Head {
    /// The head of a declared former, a member of a block.
    pub fn former(
        block: Option<&std::sync::Arc<luminus_rules::terms::Block>>,
        member: luminus_rules::terms::Member,
    ) -> Self {
        Self::Former(member_key(block, member))
    }
}

impl Rooted {
    /// A spine that starts from a member of a block.
    fn member(
        block: Option<&std::sync::Arc<luminus_rules::terms::Block>>,
        member: luminus_rules::terms::Member,
    ) -> Self {
        Self::Member(member_key(block, member))
    }
}

/// Whether a value is a variable that stands for a binder given last of
/// a call in work, while its other arguments are walked: what the search
/// reads there is open. O(the calls in work and what they give last).
fn stands_for_last(asking: &crate::view::AskingKept<'_>, value: Value) -> bool {
    asking
        .given_last_standing()
        .any(|standing| Value::from(standing) == value)
}

/// The binders of the calls in work given last that a value names,
/// anywhere in it: under a call, a constructor, a list seen as an array or
/// any other form (`Check::names_local`), as `append(d, done)` or
/// `.Initialized(v)` with `d` or `v` given last, or that an unknown it
/// waits on may name once solved. An unknown of a type of one value
/// names none: two values of such a type convert (`language/theory.md`,
/// Eta and Propositions), so what solves it fixes nothing
/// (`Check::unknown_read`). The one reader of what a value leaves open by a binder given last:
/// `is_open` reads it, and so does whoever must not write in front of a
/// statement what is bound after it begins (`luminus_checker_tokens`,
/// `names_given_last`), so an argument the search compares never names
/// one. O(the binders given last, each a walk of the value).
pub fn given_last_in(
    check: &mut Asking<'_, '_>,
    value: Value,
    found: &mut Vec<Local>,
) -> Stopping<()> {
    let standing: Vec<Local> = check.asking.given_last_standing().collect();
    if standing.iter().all(|local| found.contains(local)) {
        return Ok(());
    }
    // Named through a wait only where the value waits on an unknown a
    // reading reads; otherwise as written.
    let waits = check
        .checker
        .rules
        .converting()
        .unknown_read(value, &[])?
        .is_some();
    for local in standing {
        if found.contains(&local) {
            continue;
        }
        let named = match waits {
            true => check.checker.rules.converting().names_local(value, local)?,
            false => check
                .checker
                .rules
                .converting()
                .names_any_through(value, &[local], &[])?,
        };
        if named {
            found.push(local);
        }
    }
    Ok(())
}

/// Whether a request waits for the end of its statement
/// (`language/tokens.md`, Where the search runs): it mentions, in any
/// argument, an unknown a reading reads (`Check::unknown_read`) that is
/// no open argument of its call, as a `_` written inside an argument; the
/// open arguments are the binders the call gives last, which stand as
/// variables, and the unknowns that stand for the others it leaves out,
/// `left_out`. Or its
/// head is a binder the same call gives last, which the token written
/// there fixes (`head_given_last`). The one answer to whether a request
/// waits so. O(the head, the binders given last, and the unknowns its
/// arguments hold times `left_out`).
pub fn waits_for_its_statement(
    check: &mut Asking<'_, '_>,
    type_: Value,
    left_out: &[Unknown],
) -> Stopping<bool> {
    if head_given_last(check, type_)? {
        return Ok(true);
    }
    let Some(Headed {
        arguments: Some(arguments),
        ..
    }) = headed(check, type_)?
    else {
        return Ok(false);
    };
    for position in 0..arguments.count() {
        let argument = check
            .checker
            .rules
            .converting()
            .argument_at(arguments, position)?;
        if check
            .checker
            .rules
            .converting()
            .unknown_read(argument, left_out)?
            .is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the head of a token type is a binder the innermost call in
/// work gives last, or a spine from one, as `give: Give` with `Give` left out of the
/// same call: the type is not known where the search runs, and is a
/// request only once the token that fixes the binder is written.
/// O(the head, and the binders given last).
fn head_given_last(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<bool> {
    let Some(Head::Spine {
        root: Rooted::Local(root),
        ..
    }) = token_head(check, type_)?
    else {
        return Ok(false);
    };
    Ok(check
        .asking
        .innermost_given_last()
        .iter()
        .any(|&(_, standing)| standing == root))
}

/// The head of a token type, as the search reads it.
pub fn token_head(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<Option<Head>> {
    Ok(headed(check, type_)?.map(|headed| headed.head))
}

/// The arguments of a token type the search reads by their type.
#[derive(Clone, Copy, Default)]
pub struct Roles {
    pub address: Option<usize>,
    pub part: Option<usize>,
    pub content: Option<usize>,
}

/// A token type read by its former.
pub struct Asked {
    pub head: Head,
    /// The value of a head that is no former, which a candidate's
    /// converts with (`same_head`).
    pub function: Option<Value>,
    pub arguments: Vec<Value>,
    pub roles: Roles,
    /// The type of each argument, as the former's binder reads it under
    /// the arguments before it: the type a comparison of it is decided at.
    pub types: Vec<Value>,
}

impl Asked {
    /// What its candidates are read by: its head, and the value of a head
    /// that is no former.
    pub fn key(&self) -> (&Head, Option<Value>) {
        (&self.head, self.function)
    }
}

/// A token in hand: the local and the fields read of it to reach it, and
/// its type.
#[derive(Clone)]
pub struct Held {
    pub local: Local,
    pub path: Vec<u32>,
    pub type_: Value,
}

/// A token type read at its weak head: its head, the value of the head
/// where it is no former, and the arguments of its last call.
pub struct Headed {
    head: Head,
    pub function: Option<Value>,
    pub arguments: Option<luminus_rules::Arguments>,
    forced: Value,
}

/// How an argument a request leaves open matches a candidate's.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Matched {
    Yes,
    /// The two cannot be one: the candidate does not answer.
    No,
    /// Outside the pattern, or a comparison that waits: the candidate is
    /// counted among those that answer, and its equation waits as any
    /// comparison does.
    Doubt,
}

/// A variable of the pattern an open argument is: a binder of its call
/// given last, or an unknown.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Variable {
    Last(Local),
    Unknown(Unknown),
}

/// What each variable of the pattern met so far was matched with.
pub type Bound = Vec<(Variable, Value)>;
