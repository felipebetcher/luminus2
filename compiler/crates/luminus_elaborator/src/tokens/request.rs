//! What a request is and which candidates answer it: the head of its
//! type and the arguments the search reads by their type, the tokens of
//! the scope by head and by the root of their address, and the comparison
//! of two arguments, by conversion and then by decided equality.
//!
//! The head is keyed as Lean 4 keys its discrimination trees, by the
//! symbol at the head with a local (`.fvar`) and a projection (`.proj`)
//! as keys too, and the candidates of a key are then compared by
//! conversion where Lean asks `isDefEq` (`same_head`).
//!
//! The comparison is VeriFast's and Silicon's: VeriFast compares the
//! arguments of a heap chunk by physical equality, then an SMT query
//! (`assertions.ml`, `definitely_equal`); Silicon by literal equality,
//! then the solver (`ChunkSupporter.scala`, `findChunk`). Both take the
//! first chunk that matches; the search takes the one that answers, and
//! several are LUS4020, so the order of the scope never chooses.
//!
//! Time: O(the candidates times the arguments fixed) comparisons, a
//! decided goal only where conversion does not answer; for a former with
//! an address, only the candidates the address chose compare the rest.

use super::*;

/// A token type read at its weak head: its head, the value of the head
/// where it is no former, and the arguments of its last call.
pub(crate) struct Headed {
    pub(crate) head: Head,
    pub(crate) function: Option<Value>,
    arguments: Option<luminus_kernel::Arguments>,
    forced: Value,
}

/// Reads the head of a token type (`Head`): a former called, a variable,
/// or a spine of projections and calls that does not reduce, its last
/// call taken off as the arguments. None for a type with no head: an
/// unknown, which the request waits on; a `match` or a statement that
/// waits, which the program names the token of; and a type that may
/// convert with one of another head (`unify.rs`, `head_of`). O(the
/// spine).
pub(crate) fn headed(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<Headed>> {
    use luminus_kernel::{EliminationShape, HeadShape};
    if matches!(
        check.known_head(type_)?,
        Some(
            luminus_terms::Known::Equal { .. }
                | luminus_terms::Known::Unit
                | luminus_terms::Known::Empty
        )
    ) {
        return Ok(None);
    }
    let weak = check.weak_head(type_)?;
    let (shape, forced) = check.shape(weak)?;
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
        _ => return Ok(None),
    };
    let shape = check.neutral(neutral);
    // A call of a definition that does not unfold is the former of a type.
    if let (HeadShape::Definition(of), Some(EliminationShape::Apply(arguments)), None) =
        (shape.head, shape.elimination, shape.of)
    {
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
        HeadShape::Member(member) => match check.shape(member)? {
            (Shape::Rigid(of, _), _) => Rooted::member(of.block, of.member),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    // The value under the last call, and the spine below it.
    let (function, arguments, mut below) = match shape.elimination {
        Some(EliminationShape::Apply(arguments)) => {
            let function = match (shape.of, shape.head) {
                (Some(of), _) => Value::Neutral(of),
                (None, HeadShape::Local(local)) => Value::Local(local),
                (None, HeadShape::Member(member)) => member,
                _ => return Ok(None),
            };
            (function, Some(arguments), shape.of)
        }
        _ => (forced, None, Some(neutral)),
    };
    let mut fields = Vec::new();
    while let Some(at) = below {
        let step = check.neutral(at);
        match step.elimination {
            Some(EliminationShape::Project(field)) => fields.push(field),
            Some(EliminationShape::Apply(_)) | None => {}
            Some(_) => return Ok(None),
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

/// The head of a token type, as the search reads it.
pub(crate) fn token_head(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<Head>> {
    Ok(headed(check, type_)?.map(|headed| headed.head))
}

/// A token type read by its head and its arguments, with the role of each
/// the search reads; none where the type is not known yet to have a head.
/// The roles are read off the type of the head: a former's declared type,
/// or the type of the value of a spine, `A.Owned`, whose binders say the
/// same as a former's.
pub(super) fn read(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<Asked>> {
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
            values.push(check.argument_at(arguments, position)?);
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
        None => check.head_type(forced)?,
        Some(function) => check.type_of_waiting(function)?,
    };
    let Some(declared) = declared else {
        return Ok(None);
    };
    let mut telescope = check.telescope(declared)?;
    for (position, &value) in values.iter().enumerate() {
        if telescope.given() >= telescope.count() {
            return Ok(None);
        }
        let binder = check.parameter(&telescope)?;
        // Each read by what the kernel knows the binder's type to be.
        use luminus_terms::{Known, Memory};
        match check.known_head(binder)? {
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
/// an unknown that is no proof, or a binder of its call given last stands
/// in it, as `.Initialized(v)` with `v` given last, which the token found
/// fixes. A proof left open, as the `fits` of `retype(U = u16, at = a)`,
/// fixes nothing: two proofs of one proposition are one. The binders
/// given last are those `given_last_in` finds. O(the unknowns held, and
/// the nodes of the argument down to what stands for a binder).
pub(crate) fn is_open(check: &mut Elaborator<'_>, value: Value) -> Elab<bool> {
    if holds_unknown(check, value)? {
        return Ok(true);
    }
    let mut last = Vec::new();
    super::given_last_in(check, value, &mut last)?;
    Ok(!last.is_empty())
}

/// Whether a value holds an unknown that is no proof: an argument open
/// otherwise than by a binder its call gives last. O(the unknowns held).
pub(crate) fn holds_unknown(check: &mut Elaborator<'_>, value: Value) -> Elab<bool> {
    for unknown in check.unknowns_held(value)? {
        let proof = match check.entry_type(unknown) {
            Some(type_) => check.is_proposition(type_)?,
            None => false,
        };
        if !proof {
            return Ok(true);
        }
    }
    Ok(false)
}

/// How an argument a request leaves open matches a candidate's.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Matched {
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
pub(crate) enum Variable {
    Last(Local),
    Unknown(Unknown),
}

/// What each variable of the pattern met so far was matched with.
pub(crate) type Bound = Vec<(Variable, Value)>;

/// Matches an argument a request leaves open, wholly or in part, with the
/// candidate's (`language/tokens.md`, The search): the argument is a
/// pattern whose variables are the binders its call gives last and the
/// unknowns in it. A variable met first matches anything, and met again
/// what converts with what it matched first; a former or a constructor is
/// matched argument by argument, and two of them that differ do not
/// match; a tuple field by field; a part that holds nothing open is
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
pub(crate) fn matching(
    check: &mut Elaborator<'_>,
    asked: Value,
    theirs: Value,
    bound: &mut Bound,
) -> Elab<Matched> {
    let before = bound.len();
    crate::heads::where_it_stands(check, |check| {
        bound.truncate(before);
        matched(check, asked, theirs, bound)
    })
}

/// `matching`, read as it stands.
fn matched(
    check: &mut Elaborator<'_>,
    asked: Value,
    theirs: Value,
    bound: &mut Bound,
) -> Elab<Matched> {
    let asked = check.force(asked)?;
    let variable = match check.shape(asked)? {
        (Shape::Unknown { unknown, .. }, _) => Some(Variable::Unknown(unknown)),
        (Shape::Local(local), _) if super::stands_for_last(check, asked) => {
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
    let theirs = check.weak_head(theirs)?;
    match (check.shape(asked)?, check.shape(theirs)?) {
        ((Shape::Rigid(one, ones), _), (Shape::Rigid(other, others), _)) => {
            let same = crate::shapes::same_member(&one, &other);
            if !same {
                return Ok(
                    if data_member(check, one.block, one.member)
                        && data_member(check, other.block, other.member)
                    {
                        Matched::No
                    } else {
                        Matched::Doubt
                    },
                );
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
        _ => Ok(Matched::Doubt),
    }
}

/// The arguments of two calls of one member, or the fields of two tuples,
/// matched in order: no where one is no, else in doubt where one is.
fn matched_all(
    check: &mut Elaborator<'_>,
    ones: luminus_kernel::Arguments,
    others: luminus_kernel::Arguments,
    bound: &mut Bound,
) -> Elab<Matched> {
    let mut answer = Matched::Yes;
    for position in 0..ones.count() {
        let one = check.argument_at(ones, position)?;
        let other = check.argument_at(others, position)?;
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
fn compared(check: &mut Elaborator<'_>, one: Value, other: Value) -> Elab<Matched> {
    Ok(if check.converts_as_it_stands(one, other)? {
        Matched::Yes
    } else if computed(check, one)? && computed(check, other)? {
        Matched::No
    } else {
        Matched::Doubt
    })
}

/// Whether a member is a former or a constructor: two calls of two such
/// are never one.
fn data_member(
    check: &mut Elaborator<'_>,
    block: Option<&std::sync::Arc<luminus_terms::Block>>,
    member: luminus_terms::Member,
) -> bool {
    use luminus_terms::Read as _;
    let declaration = match block {
        Some(block) => block.declaration(member),
        None => check.writer().declaration(member),
    };
    matches!(
        declaration,
        Some(
            luminus_terms::Declaration::Former { .. }
                | luminus_terms::Declaration::Constructor { .. }
        )
    )
}

/// The address of a token type, where its former has one.
pub(crate) fn address_of(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<Value>> {
    let Some(asked) = read(check, type_)? else {
        return Ok(None);
    };
    Ok(asked.roles.address.map(|at| asked.arguments[at]))
}

/// The tokens of a head in scope, innermost first: those no use on the
/// path to here spent, and those spent with where. `function`, the value
/// of a head that is no former, is what each candidate's converts with.
pub(super) fn candidates(
    check: &mut Elaborator<'_>,
    (head, function): (&Head, Option<Value>),
) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let tokens = crate::unify::tokens_here(check, head)?;
    let tokens = same_head(check, function, tokens)?;
    sorted(check, tokens)
}

/// The tokens of a head in scope at the roots of the class of an
/// address (`addresses.rs`), innermost first by root: those no use on the
/// path to here spent, and those spent with where.
pub(super) fn at_class(
    check: &mut Elaborator<'_>,
    (head, function): (&Head, Option<Value>),
    address: Value,
) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let key = crate::addresses::key(check, head, Some(address))?;
    let tokens = of_class(check, key)?
        .into_iter()
        .filter(|token| &token.head == head)
        .collect();
    let tokens = same_head(check, function, tokens)?;
    sorted(check, tokens)
}

/// The tokens in scope at the roots of the class of a key
/// (`addresses.rs`, The class), innermost first by root: the one reader
/// of the tokens kept by the root of their address, so a name bound in
/// front to an address, as `index` binds one, is read through its
/// equation by whoever asks. O(the links of the class and the tokens of
/// its roots).
pub(super) fn of_class(
    check: &mut Elaborator<'_>,
    key: crate::addresses::Root,
) -> Elab<Vec<crate::unify::Token>> {
    let mut roots: Vec<crate::addresses::Root> = match key {
        crate::addresses::Root::Local(root) => crate::addresses::class(check, root)?
            .into_iter()
            .map(crate::addresses::Root::Local)
            .collect(),
        other => vec![other],
    };
    // A token whose address starts from a part of a loop's head may be at
    // any address: it is read where the search compares it.
    if !roots.contains(&crate::addresses::Root::Waiting) {
        roots.push(crate::addresses::Root::Waiting);
    }
    let mut tokens = Vec::new();
    for root in roots {
        tokens.extend(crate::unify::tokens_at(check, root)?);
    }
    Ok(tokens)
}

/// The tokens of one key whose head is the one asked: for a head that is
/// no former, those whose value converts with `function` (`Head`). One
/// conversion of two spines for each.
fn same_head(
    check: &mut Elaborator<'_>,
    function: Option<Value>,
    tokens: Vec<crate::unify::Token>,
) -> Elab<Vec<crate::unify::Token>> {
    let Some(function) = function else {
        return Ok(tokens);
    };
    let mut kept = Vec::with_capacity(tokens.len());
    for token in tokens {
        let Some(theirs) = headed(check, token.type_)?.and_then(|headed| headed.function) else {
            continue;
        };
        if check.converts_as_it_stands(theirs, function)? {
            kept.push(token);
        }
    }
    Ok(kept)
}

/// Tokens of the scope sorted into those no use on the path to here
/// spent, and those spent with where.
pub(super) fn sorted(
    check: &mut Elaborator<'_>,
    tokens: Vec<crate::unify::Token>,
) -> Elab<(Vec<Held>, Vec<Spent>)> {
    let (mut live, mut spent) = (Vec::new(), Vec::new());
    let mut by_path = Vec::new();
    for token in tokens {
        // A token a request that waits claimed is that request's
        // (`waiting.rs`).
        if claimed(check, token.local, &token.path).is_some() {
            continue;
        }
        // A lambda uses no token of the scope around it: it would capture
        // it (`language/syntax.md`, Lambdas). Its environment reads one
        // (`environment.rs`).
        if check.made_outside_lambda(token.local)
            && !crate::environment::offers(check, token.local, &token.path)
        {
            continue;
        }
        // A local a join point, a label or a loop is handed stands for the
        // one outside, which its body reads no more.
        let origin = check.elaboration.origin_of(token.local);
        let innermost = check
            .elaboration
            .standing_for(origin)
            .is_none_or(|(_, standing)| standing == token.local);
        if !innermost {
            continue;
        }
        // A field of a record a statement opened is the name the
        // statement gave it, used by that name or by the path.
        if let Some(field) = crate::unify::named_field(check, token.local, &token.path)? {
            if let Some(place) =
                crate::tokens::index::spent_through_field(check, token.local, &token.path)
            {
                by_path.push((field, place));
            }
            continue;
        }
        // A record opened into names that its value does not name is
        // read through those names.
        if !token.path.is_empty() && crate::tokens::index::opened_into_names(check, token.local) {
            continue;
        }
        let held = Held {
            local: token.local,
            path: token.path,
            type_: token.type_,
        };
        match crate::unify::spent_whole(check, held.local, &held.path, held.type_)? {
            Some(place) => spent.push((held, place)),
            None => live.push(held),
        }
    }
    // A name whose field a use by the path spent is spent there.
    for (field, place) in by_path {
        if let Some(at) = live
            .iter()
            .position(|held| held.local == field && held.path.is_empty())
        {
            spent.push((live.remove(at), crate::names::Place::of_spot(place)));
        }
    }
    Ok((live, spent))
}

/// The answer of a former with no address: the one candidate each
/// argument of whose type the request fixes is proved the same
/// (`same_argument`), cast to the arguments asked where one is proved
/// so and does not convert; the open ones the token fixes. Several that
/// answer are LUS4020, and none leaves the request missing, with where a
/// token of the former went. O(the candidates times the arguments fixed)
/// comparisons, each a decided goal only where conversion does not
/// answer.
pub(super) fn by_arguments(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    live: Vec<Held>,
    spent: &[Spent],
    moves: bool,
) -> Elab<Found> {
    let (fitting, not_held) = answering(check, node, asked, live)?;
    // A candidate that answers but at a log whose index does not grow from
    // the start the request asks: a log only grows.
    if fitting.is_empty()
        && let Some(not_held) = not_held
    {
        return Err(crate::log_entries::not_held(check, at_node(node), not_held));
    }
    // Where the address is open, the candidates that answer are the
    // pieces of one token only where they stand at one address: tokens at
    // two are two answers (`address.rs`, `at_open_address`).
    if let Some(at) = asked.roles.address
        && let [first, rest @ ..] = &fitting[..]
    {
        let address = argument_of(check, first.held.type_, at)?;
        for fit in rest {
            let theirs = argument_of(check, fit.held.type_, at)?;
            if !check.converts_as_it_stands(theirs, address)? {
                return Err(several(check, node, fitting.iter().map(|fit| &fit.held)));
            }
        }
    }
    // A token with a part is taken by part: the pieces that answer but
    // for their part are one token (`address.rs`, `taken`).
    if asked.roles.part.is_some() && !fitting.is_empty() {
        if !moves
            && (fitting.len() > 1
                || fitting
                    .iter()
                    .any(|fit| !fit.proved.is_empty() || !fit.logged.is_empty()))
        {
            return Err(no_room(check, node));
        }
        let mut pieces = Vec::with_capacity(fitting.len());
        for fit in fitting {
            pieces.push(match fit.proved.is_empty() && fit.logged.is_empty() {
                true => fit.held,
                false => cast_fit(check, node, fit, asked)?,
            });
        }
        return Ok(match taken(check, node, asked, None, pieces, moves)? {
            Taken::Held(held) => Found::Token(held),
            Taken::Waits { held, on } => Found::Deferred { held, on },
        });
    }
    match <[Fit; 1]>::try_from(fitting) {
        Ok([fit]) if fit.proved.is_empty() && fit.logged.is_empty() => Ok(Found::Token(fit.held)),
        Ok(_) if !moves => Err(no_room(check, node)),
        Ok([fit]) => Ok(Found::Token(cast_fit(check, node, fit, asked)?)),
        Err(fitting) if fitting.is_empty() => {
            Ok(Found::Missing(spent.first().and_then(|(_, place)| *place)))
        }
        Err(fitting) => Err(several(check, node, fitting.iter().map(|fit| &fit.held))),
    }
}

/// A candidate that answers a request: the positions of the arguments
/// proved the same that do not convert, and of those at a log, each with
/// the index it is cast to there, what the request left open there in
/// the place of the entries, and what was taken off.
pub(super) struct Fit {
    pub(super) held: Held,
    pub(super) proved: Vec<usize>,
    pub(super) logged: Vec<(usize, Value, Value, crate::log_entries::Taken)>,
}

/// A candidate's index at a log, and the start the request asks it to
/// grow from, which it does not hold.
pub(super) type NotHeld = (Value, Value);

/// The candidates that answer a request, innermost first: those each
/// argument of whose type the request fixes is proved the same, and each
/// it leaves open matches (`matching`); and the first that would answer
/// but at a log whose index does not grow from the start the request
/// asks, with that index and that start.
pub(super) fn answering(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Asked,
    live: Vec<Held>,
) -> Elab<(Vec<Fit>, Option<NotHeld>)> {
    let mut not_held = None;
    let mut fixed = Vec::with_capacity(asked.arguments.len());
    for &argument in &asked.arguments {
        fixed.push(!is_open(check, argument)?);
    }
    let mut fitting = Vec::new();
    'candidates: for held in live {
        let mut proved = Vec::new();
        let mut logged = Vec::new();
        let mut held_not = None;
        let mut bound = Bound::new();
        // The logs of the former, read only where the request leaves an
        // argument open, which a log may answer.
        let logs = match fixed.iter().all(|fixed| *fixed) {
            true => Vec::new(),
            false => crate::log_entries::logs_of(check, held.type_)?,
        };
        for (position, &argument) in asked.arguments.iter().enumerate() {
            // The part chooses no candidate: a token is taken by part.
            if Some(position) == asked.roles.part {
                continue;
            }
            let theirs = argument_of(check, held.type_, position)?;
            if !fixed[position] {
                if let Some(log) = logs.iter().find(|log| log.position == position) {
                    use crate::log_entries::Answers;
                    match crate::log_entries::answers(check, log, (argument, theirs), &mut bound)? {
                        Answers::Apart => continue 'candidates,
                        Answers::NotHeld(start) => {
                            held_not = Some((theirs, start));
                            continue;
                        }
                        Answers::Found(index, rest, taken) => {
                            logged.push((position, index, rest, taken));
                            continue;
                        }
                        Answers::NoJoin => {}
                    }
                }
                if matching(check, argument, theirs, &mut bound)? == Matched::No {
                    continue 'candidates;
                }
                continue;
            }
            match same_argument(check, node, asked.types[position], theirs, argument, false)? {
                Same::Converts => {}
                Same::Proved(_) => proved.push(position),
                Same::Stopped(spent) => return Err(budget(check, node, spent)),
                Same::Apart | Same::Doubt(_) | Same::Waits(_) => continue 'candidates,
            }
        }
        if let Some(held_not) = held_not {
            not_held.get_or_insert(held_not);
            continue;
        }
        fitting.push(Fit {
            held,
            proved,
            logged,
        });
    }
    // Where some candidate converts, those answer: one proved the same
    // otherwise, as by a contradiction in scope, names no other, as an
    // address does (`by_address`).
    if fitting.iter().any(|fit| fit.proved.is_empty()) {
        fitting.retain(|fit| fit.proved.is_empty());
    }
    Ok((fitting, not_held))
}

/// An argument of a token type, by its position.
pub(super) fn argument_of(
    check: &mut Elaborator<'_>,
    type_: Value,
    position: usize,
) -> Elab<Value> {
    let Some(Headed {
        arguments: Some(arguments),
        ..
    }) = headed(check, type_)?
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok(check.argument_at(arguments, position)?)
}

/// Two arguments compared.
pub(super) enum Same {
    /// One converts with the other.
    Converts,
    /// Decided equality proves them the same: the proof.
    Proved(Value),
    Apart,
    /// Neither is proved: what the arithmetic found.
    Doubt(String),
    /// Neither is proved, and what the decision read waits on that
    /// unknown, not solved yet: the answer may still change.
    Waits(Unknown),
    /// This budget stopped the decision.
    Stopped(Budget),
}

/// Compares an argument a candidate holds with the one a request fixes,
/// of the type `of`, whatever it is: by conversion, then by decided
/// equality (`language/tokens.md`, The search). Where `apart` asks it, a
/// pair not proved the same is decided apart or left in doubt, as an
/// address is; otherwise it is in doubt. What the decision logs stands
/// nowhere: only its answer is read. The search chooses where it stands,
/// so the two are read there (`heads::where_it_stands`).
pub(super) fn same_argument(
    check: &mut Elaborator<'_>,
    node: Node,
    of: Value,
    theirs: Value,
    asked: Value,
    apart: bool,
) -> Elab<Same> {
    crate::heads::where_it_stands(check, |check| {
        compared_same(check, node, of, theirs, asked, (apart, true))
    })
}

/// `same_argument`, with no part of a loop's head kept: where paths meet,
/// a part that differs opens, and where the search stands the door
/// around it keeps what it rested on (`same_argument`).
fn compared_same(
    check: &mut Elaborator<'_>,
    node: Node,
    of: Value,
    theirs: Value,
    asked: Value,
    (apart, in_front): (bool, bool),
) -> Elab<Same> {
    if check.converts_with_parts_open(theirs, asked)? {
        return Ok(Same::Converts);
    }
    // The search's proof that the two are the same, and the move that
    // casts along it, stand in front of the statement, so an argument
    // that names a binder its call gives last, bound after the statement
    // begins, has no proof there: refused here, where it is asked, and
    // not answered as not proved.
    if in_front && super::names_given_last(check, asked)? {
        return Err(super::report::no_room(check, node));
    }
    // Two closed values that compute to a form, as two literals, are
    // values: conversion has told them apart, and no hypothesis, nor a
    // contradiction of the scope, makes them one. A stuck call may be
    // equal to another by a hypothesis, and is decided.
    if computed(check, theirs)? && computed(check, asked)? {
        return Ok(Same::Apart);
    }
    check.aside(|check| decided(check, node, of, theirs, asked, apart))
}

/// Whether two parts where paths meet are one, as every meeting compares
/// them (`language/syntax.md`, Where paths meet, Parts that differ): by
/// conversion, then by decided equality in the scope where the walk
/// stands. A decision a budget stopped is that budget's error, so no
/// part opens because a limit ran out.
pub(crate) fn same_part(
    check: &mut Elaborator<'_>,
    node: Node,
    of: Value,
    one: Value,
    other: Value,
) -> Elab<bool> {
    match compared_same(check, node, of, one, other, (false, false))? {
        Same::Converts | Same::Proved(_) => Ok(true),
        // A comparison that waits fails: the part opens (`heads.rs`).
        Same::Apart | Same::Doubt(_) | Same::Waits(_) => Ok(false),
        Same::Stopped(spent) => Err(budget(check, node, spent)),
    }
}

/// Whether a value is closed and computes to a form at its head.
fn computed(check: &mut Elaborator<'_>, value: Value) -> Elab<bool> {
    Ok(check.is_closed(value)? && !matches!(check.weak_head(value)?, Value::Neutral(_)))
}

/// Two arguments that do not convert, compared by decided equality.
fn decided(
    check: &mut Elaborator<'_>,
    node: Node,
    of: Value,
    theirs: Value,
    asked: Value,
    apart: bool,
) -> Elab<Same> {
    let Some(goal) =
        crate::casts::equation_goal(check, crate::elaboration::node(node), [of, theirs, asked])?
    else {
        return Ok(Same::Doubt(
            "the two are not of one type, and no equation of them can be stated".to_string(),
        ));
    };
    let why = match prove(check, node, goal)? {
        Proved::Yes(proof) => return Ok(Same::Proved(proof)),
        Proved::Stopped(budget) => return Ok(Same::Stopped(budget)),
        Proved::No(why) => why,
        Proved::Waits(on) if !apart => return Ok(Same::Waits(on)),
        Proved::Waits(_) => String::new(),
    };
    if !apart {
        return Ok(Same::Doubt(why));
    }
    let Some(not) = crate::contents::library_value(check, Role::Not, &[goal])? else {
        return Ok(Same::Doubt(why));
    };
    Ok(match prove(check, node, not)? {
        Proved::Yes(_) => Same::Apart,
        Proved::Stopped(budget) => Same::Stopped(budget),
        Proved::No(_) | Proved::Waits(_) => Same::Doubt(why),
    })
}

/// A goal decided where the search stands.
pub(crate) enum Proved {
    Yes(Value),
    No(String),
    Stopped(Budget),
    /// What it read waits on that unknown, not solved yet. The search
    /// writes its moves where it stands and cannot wait: it goes on as
    /// where nothing is proved, and stops with what it waited on
    /// (LUS2002) where that would end in an error.
    Waits(Unknown),
}

/// Decides a goal quietly, from the hypotheses where the search stands:
/// its proof, or what was found against it.
pub(crate) fn prove(check: &mut Elaborator<'_>, node: Node, goal: Value) -> Elab<Proved> {
    use crate::deciders::Quietly;
    let values = |check: &mut Elaborator<'_>, refutation: crate::deciders::Refutation| {
        refutation.values(check)
    };
    Ok(
        match crate::deciders::quietly(check, goal, Some(at_node(node)), None, values)? {
            Quietly::Proved(proof) => Proved::Yes(proof),
            Quietly::Stopped(budget) => Proved::Stopped(budget),
            Quietly::Refuted(values) => Proved::No(values),
            Quietly::Blocked(on) => Proved::Waits(on),
            Quietly::NoAnswer => Proved::No(String::new()),
        },
    )
}
