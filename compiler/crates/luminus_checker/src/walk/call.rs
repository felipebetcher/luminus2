//! The entries of a call, read against the binders of its callee
//! (`language/syntax.md`, Application). A call, a constructor, a tuple, a
//! lambda and a pattern read their entries here, so the rule has one text.
//!
//! **The driver of a call.** The rule of a call and of a tuple is a value
//! the checker advances (`luminus_rules`, `call.rs`), here alone
//! (`driven`): each binder it asks is answered by the caller's walk of
//! its entry or operand, the search for what is given last runs where
//! the others are walked, and a comparison it finds blocked goes to
//! unification (`asking/unify.rs`, `undecided`) before the rule goes on.
//!
//! **One order.** The entries stand in the order of the declaration and
//! each is read by its place: one walk over the entries with a cursor
//! over the binders. `name = e` fills the binder of that name, which
//! stands after the cursor; any other entry fills the next written binder
//! after it. A binder is written where it has no default, and implicit
//! where it has one. An entry for a binder before the cursor that nothing
//! filled is LUS2058. Its fix writes the entries in the order the names
//! say was meant: the named ones at their binders, the others at the
//! written binders no name took, in order, which is the reading a list in
//! order gives (the two agree on every list in order, so the fix keeps
//! what an accepted list means).
//!
//! **Names where the callee runs.** At a counted callee an entry that is
//! not `name = e` is the bare name of the binder it fills, or it is
//! LUS2059, one for each entry. Its fix writes the name, but where the
//! entry is the bare name of another binder of the callee: only the
//! program knows which of the two it meant.
//!
//! **One entry.** The one entry of a constructor or of a tuple that is a
//! bare name of one of its fields fills that field; in a tuple pattern it
//! must be one (LUS2011), but where the fields have no names, as the
//! tuple of the equalities of two types (`language/theory.md`, Equality).
//!
//! **A binder with no entry** at a call is found: it becomes an unknown
//! that carries its name and its default, which the end of its statement
//! reads (`asking/unify.rs`). A written binder that runs is never found, and
//! leaving it out is refused here. A token is an unknown that no
//! comparison solves: the search fills it.
//!
//! Time: O(the entries and the binders), and O(e log e) for the fix of
//! LUS2058 over `e` entries. A name is found among the binders by a scan,
//! and by a map where the binders are many. Space: one slot for each
//! binder.

use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_rules::terms::Class;
use luminus_rules::{
    Asked, DefaultShape, Expected, Held, Parameter, Refusal, Sign, Standing, Typed,
};
use luminus_syntax::{Expression, Node, Pattern, Statement, Token};

use crate::asking::unify::is_fact;
use crate::state::elaboration::{Elab, Elaborator, node as at_node, token as at_token};
use crate::state::path_index;
use crate::state::unknowns::Purpose;
use crate::tokens::moves::written;
use crate::tokens::waiting::{claimed_by_type, moved_token};
use crate::tokens::{CallInWork, refuted_arguments};
use crate::walk::expression::check_against;
use luminus_structures::Map;

/// What the entries are applied to, for whether they are named.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Callee {
    /// A function that runs or is tracked, a loop, or a constructor or a
    /// tuple of a type that is not of class `ghost`: each written binder
    /// is given under its name.
    Counted,
    /// An erased function, a type former, a constructor or a tuple of a
    /// type of class `ghost`, or the list of a lambda: read by place.
    Erased,
}

/// What the entries of a list are: values, or patterns.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Entries {
    Values,
    Patterns,
}

impl Entries {
    /// The section whose rule reads the entries: that of a call for
    /// values, and that of a `match` for patterns.
    fn section(self) -> &'static str {
        match self {
            Entries::Values => "syntax.md#application",
            Entries::Patterns => "syntax.md#match",
        }
    }
}

/// What one entry that is a bare name means.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum One {
    /// What it means among others: a call, a lambda, a former.
    ByPlace,
    /// The field of its name where there is one: a constructor, a tuple
    /// value.
    Field,
    /// The field of its name, which must exist: a tuple pattern.
    FieldOnly,
}

/// The name an entry is, where it is a bare name.
fn bare(statement: Statement<'_>, entries: Entries, value: Node) -> Option<Token> {
    match entries {
        Entries::Values => match statement.expression(value) {
            Expression::Name(name) => Some(name),
            _ => None,
        },
        Entries::Patterns => match statement.pattern(value) {
            Pattern::Name(name) => Some(name),
            _ => None,
        },
    }
}

/// How many binders a scan for a name is taken over a map for.
const SCANNED: usize = 8;

/// The node of the entry of each binder, in the order of the binders;
/// none for a binder the list leaves out.
pub(crate) fn read_entries(
    check: &mut Elaborator<'_>,
    node: Node,
    entries: impl Iterator<Item = Node>,
    signs: &[Sign],
    callee: Callee,
    kind: Entries,
    one: One,
) -> Elab<Vec<Option<Node>>> {
    let statement = check.elaboration.statement;
    let entries: Vec<Node> = entries.collect();
    let by_name: Option<Map<&str, usize>> = (signs.len() > SCANNED).then(|| {
        let mut map = Map::with_capacity(signs.len());
        for (position, sign) in signs.iter().enumerate().rev() {
            if let Some(name) = &sign.name {
                map.insert(name.as_str(), position);
            }
        }
        map
    });
    let find = |written: &str| match &by_name {
        Some(map) => map.get(written).copied(),
        None => signs
            .iter()
            .position(|sign| sign.name.as_deref() == Some(written)),
    };
    let mut filled: Vec<Option<Node>> = vec![None; signs.len()];
    // One bare name of a constructor or a tuple names its field.
    if let [entry] = entries[..]
        && one != One::ByPlace
    {
        let form = statement.entry(entry);
        if let (None, Some(name)) = (form.name, bare(statement, kind, form.value)) {
            let written = statement.token_text(name);
            match find(written) {
                Some(position) => {
                    filled[position] = Some(form.value);
                    return Ok(filled);
                }
                // A field with no name is taken by its place.
                None if one == One::FieldOnly && signs.iter().any(|sign| sign.name.is_some()) => {
                    return Err(check.elaboration.error_found_by(
                        Code::NoSuchField,
                        "syntax.md#tuple-types",
                        at_token(name),
                        Message::new("no field is named `{name}`")
                            .with("name", Named::Text(written.to_owned())),
                    ));
                }
                None => {}
            }
        }
    }
    // The binder each entry fills, and the entries read by their place.
    let mut cursor = 0;
    let mut by_place: Vec<(Node, usize)> = Vec::new();
    for &entry in &entries {
        let form = statement.entry(entry);
        let position = if let Some(name) = form.name {
            let written = statement.token_text(name);
            match find(written) {
                None => {
                    return Err(check.elaboration.error_found_by(
                        Code::NoBinderOfThatName,
                        kind.section(),
                        at_token(name),
                        Message::new("no binder is named `{name}`")
                            .with("name", Named::Text(written.to_owned())),
                    ));
                }
                Some(position) if filled[position].is_some() => {
                    return Err(check.elaboration.error(
                        Code::EntryMissingOrGivenTwice,
                        at_token(name),
                        Message::new("`{name}` is given twice")
                            .with("name", Named::Text(written.to_owned())),
                    ));
                }
                Some(position) if position < cursor => {
                    return Err(out_of_order(check, kind, &entries, signs, entry, find));
                }
                Some(position) => position,
            }
        } else {
            let next = (cursor..signs.len()).find(|&at| signs[at].asked == Asked::Written);
            match next {
                Some(position) => {
                    by_place.push((entry, position));
                    position
                }
                None if (0..cursor)
                    .any(|at| signs[at].asked == Asked::Written && filled[at].is_none()) =>
                {
                    return Err(out_of_order(check, kind, &entries, signs, entry, find));
                }
                None => {
                    let written = signs
                        .iter()
                        .filter(|sign| sign.asked == Asked::Written)
                        .count();
                    return Err(check.elaboration.error(
                        Code::WrongNumberOfArguments,
                        at_node(node),
                        Message::new(
                            "more entries by place than written binders: {count} are asked",
                        )
                        .with("count", Named::Count(written as u64)),
                    ));
                }
            }
        };
        filled[position] = Some(form.value);
        cursor = position + 1;
    }
    if callee == Callee::Counted {
        unnamed(check, kind, signs, &by_place, find)?;
    }
    Ok(filled)
}

/// LUS2059 for each entry of a counted callee read by its place that is
/// not the bare name of its binder, with the name written as its fix but
/// where it is the bare name of another binder.
fn unnamed(
    check: &mut Elaborator<'_>,
    kind: Entries,
    signs: &[Sign],
    by_place: &[(Node, usize)],
    find: impl Fn(&str) -> Option<usize>,
) -> Elab<()> {
    let statement = check.elaboration.statement;
    let mut reported = false;
    for &(entry, position) in by_place {
        // A binder with no name is given by its place alone.
        let Some(name) = signs[position].name.as_deref() else {
            continue;
        };
        let value = statement.entry(entry).value;
        let other = match bare(statement, kind, value) {
            Some(written) if statement.token_text(written) == name => continue,
            Some(written) => find(statement.token_text(written)).is_some(),
            None => false,
        };
        let run = &mut check.elaboration;
        let place = run.place(at_node(value));
        let mut diagnostic = Diagnostic::new(
            Code::EntryWithoutName,
            place,
            Message::new("this entry fills `{name}`: write `{name} = ...`")
                .with("name", Named::Text(name.to_owned())),
        )
        .found_by(kind.section());
        if !other {
            let first = statement.first_token(value);
            let text = statement.token_text(first);
            diagnostic =
                diagnostic.with_edit(run.place(at_token(first)), format!("{name} = {text}"));
        }
        run.logs.diagnostics.push(diagnostic);
        reported = true;
    }
    if reported {
        return Err(crate::state::elaboration::Stop::Reported);
    }
    Ok(())
}

/// LUS2058 at `at`, an entry that stands after one for a binder declared
/// later, with the entries in order as its fix: each named entry at its
/// binder, and the others at the written binders no name took, in order.
/// Where some entry has no binder in that reading, there is no fix.
fn out_of_order(
    check: &mut Elaborator<'_>,
    kind: Entries,
    entries: &[Node],
    signs: &[Sign],
    at: Node,
    find: impl Fn(&str) -> Option<usize>,
) -> crate::state::elaboration::Stop {
    let statement = check.elaboration.statement;
    let named: Vec<Option<usize>> = entries
        .iter()
        .map(|&entry| {
            statement
                .entry(entry)
                .name
                .and_then(|name| find(statement.token_text(name)))
        })
        .collect();
    let mut taken = vec![false; signs.len()];
    for position in named.iter().flatten() {
        taken[*position] = true;
    }
    let mut open = (0..signs.len()).filter(|&at| signs[at].asked == Asked::Written && !taken[at]);
    let meant: Option<Vec<(usize, usize)>> = named
        .iter()
        .enumerate()
        .map(|(index, named)| named.or_else(|| open.next()).map(|binder| (binder, index)))
        .collect();
    let run = &mut check.elaboration;
    let mut diagnostic = Diagnostic::new(
        Code::EntryOutOfOrder,
        run.place(at_node(at)),
        Message::new("the entries go in the order of the declaration"),
    )
    .found_by(kind.section());
    if let Some(mut meant) = meant {
        meant.sort_unstable();
        if meant.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            run.logs.diagnostics.push(diagnostic);
            return crate::state::elaboration::Stop::Reported;
        }
        for (index, &(_, from)) in meant.iter().enumerate() {
            if from != index {
                let text = statement.node_text(entries[from]);
                diagnostic = diagnostic.with_edit(run.place(at_node(entries[index])), text);
            }
        }
    }
    run.logs.diagnostics.push(diagnostic);
    crate::state::elaboration::Stop::Reported
}

/// What the checker answers for a binder the rule of a call asks:
/// its part, or that it gives it last, with the node the search for it
/// is blamed at.
pub(crate) enum Answer {
    Given(Typed),
    Last(Node),
}

impl From<Typed> for Answer {
    fn from(typed: Typed) -> Self {
        Self::Given(typed)
    }
}

/// The argument of a binder of a call, a constructor or a tuple: its
/// entry against the type of the binder, or what stands for a binder left
/// out. The term is kept for the application, and the answer is its
/// value.
pub(crate) fn argument(
    check: &mut Elaborator<'_>,
    call: Node,
    entry: Option<Node>,
    parameter: Parameter,
    sign: &Sign,
) -> Elab<Answer> {
    match entry {
        // A `_` given to a token, or to a binder given last, is left out.
        Some(entry)
            if crate::walk::expression::left_out(check, Some(entry))
                && (crate::tokens::goes_last(check, parameter.position)
                    || one_token(check, &parameter)?) =>
        {
            left_out(check, entry, parameter, sign)
        }
        Some(entry) => {
            let began = check.began();
            let typed = check_against(check, entry, parameter.expected)?;
            // An argument that gives a new value is bound in front of the
            // statement, and its name is given.
            Ok(Answer::Given(crate::walk::front::named(
                check, entry, began, typed,
            )?))
        }
        None => left_out(check, call, parameter, sign),
    }
}

/// Whether a binder is a token of one value, which a call that leaves it
/// out gives last, for the search to find once the call's other
/// arguments are walked.
fn one_token(check: &mut Elaborator<'_>, parameter: &Parameter) -> Elab<bool> {
    if parameter.erased {
        return Ok(false);
    }
    let type_ = parameter.expected.type_();
    match check.class_of(type_) {
        Ok(class) => Ok(class.in_program == luminus_rules::Answer::No
            && class.used_once == luminus_rules::Answer::Yes
            && check.one_value_type(type_)?),
        Err(Refusal::Stuck(_)) => Ok(false),
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong.into()),
    }
}

/// What stands for a binder a call leaves out: an unknown of its type,
/// which carries what the end of the statement needs to fill it. A written
/// binder that runs is refused.
fn left_out(
    check: &mut Elaborator<'_>,
    call: Node,
    parameter: Parameter,
    sign: &Sign,
) -> Elab<Answer> {
    let held = if parameter.erased {
        Ok(Held::Ghost)
    } else {
        check.held(parameter.mark, parameter.expected.type_(), Held::Linear)
    };
    let name = sign.name.clone();
    let default = match parameter.default {
        DefaultShape::Given(default) => Some(default),
        DefaultShape::Written | DefaultShape::Found => None,
    };
    // What the call gives last: a token of one value, searched for once
    // the other arguments are walked, at the first given last, and the
    // binders its type reads, made then, so that they stand after its
    // moves.
    if crate::tokens::goes_last(check, parameter.position) {
        if !parameter.last {
            let type_ = parameter.expected.type_();
            if matches!(held, Ok(Held::Tracked) | Err(Refusal::Stuck(_)))
                || crate::asking::unify::is_fact(check, type_)?
            {
                crate::tokens::asked_last(check, parameter.position, type_, parameter.mark);
            }
            crate::tokens::asked_empty(check, type_)?;
            return Ok(Answer::Last(call));
        }
        if let Some(found) = crate::walk::call::answered_last(check, call, parameter, name.clone())?
        {
            return Ok(Answer::Given(found));
        }
    }
    let role = match held {
        Ok(Held::Tracked) => Purpose::Token {
            name,
            later: crate::state::path_index::later(check),
            default,
            mark: parameter.mark,
        },
        Ok(Held::Free | Held::Linear) if sign.asked == Asked::Written => {
            return Err(check.elaboration.error(
                Code::WrongNumberOfArguments,
                at_node(call),
                Message::new("`{name}` runs, and no entry gives it")
                    .with("name", Named::Text(name.unwrap_or_default())),
            ));
        }
        // A default on a binder that runs is refused where it is
        // declared.
        Ok(_) => Purpose::Binder {
            name,
            default,
            owed: None,
        },
        Err(Refusal::Stuck(_)) => Purpose::Binder {
            name,
            default,
            owed: (sign.asked == Asked::Written)
                .then_some((parameter.mark, parameter.expected.type_())),
        },
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong.into()),
    };
    let (unknown, typed) =
        crate::asking::unify::unknown_at(check, parameter.expected, at_node(call), role)?;
    // A proposition whose type holds no unknown is answered where it
    // stands, by a hypothesis in scope or a decider; only one whose type
    // holds an unknown waits for the end of its statement, after the
    // tokens (`language/syntax.md`, A proposition left out). So a token
    // the call gives last, whose type reads its proof, is searched for
    // with that proof in scope.
    let type_ = parameter.expected.type_();
    if check.is_proposition(type_)? && !check.holds_unknown(type_)? {
        crate::tokens::stages::answered_where_it_stands(check, unknown)?;
    }
    Ok(Answer::Given(typed))
}

/// A `_` in the place of an expression: an unknown, where it stands in an
/// erased position or is given to a binder that does not run; a place the
/// search fills, where it is given to a token; refused where a value of
/// the program is asked (`language/syntax.md`, Holes). `expected` is its
/// type, where one is known.
pub(crate) fn hole(
    check: &mut Elaborator<'_>,
    node: Node,
    expected: Option<Expected>,
) -> Elab<Typed> {
    // A `_` of a signature is the binder made for it.
    let run = &mut check.elaboration;
    let of_signature = run
        .of_statement
        .signature_holes
        .iter()
        .rev()
        .find(|(hole, _, _)| *hole == node)
        .copied();
    if let Some((_, _, local)) = of_signature {
        let typed = check.variable(luminus_rules::Fresh::NEW, local)?;
        return match expected {
            Some(expected) => crate::tokens::checked::checked(check, node, typed, expected),
            None => Ok(typed),
        };
    }
    let held = match check.standing() {
        Standing::Erased => Ok(Held::Ghost),
        Standing::Held {
            type_,
            mark,
            inside,
        } => check.held(mark, type_, inside),
        Standing::Result { type_ } => check.held(None, type_, Held::Linear),
        // The type found for the value says how it is held: where it
        // runs, nothing but a written value fixes it.
        Standing::Untyped => Ok(Held::Ghost),
        // The checker computes it: what it finds is closed.
        Standing::Constant { .. } => Ok(Held::Ghost),
    };
    let owed = |check: &Elaborator<'_>| match check.standing() {
        Standing::Held { type_, mark, .. } => Some((mark, type_)),
        Standing::Result { type_ } => Some((None::<Class>, type_)),
        Standing::Erased | Standing::Untyped | Standing::Constant { .. } => None,
    };
    let role = match held {
        Ok(Held::Ghost) => Purpose::Hole { owed: None },
        Ok(Held::Tracked) => Purpose::Token {
            name: None,
            later: crate::state::path_index::later(check),
            default: None,
            mark: match check.standing() {
                Standing::Held {
                    inside: Held::Tracked,
                    ..
                } => Some(Class::Tracked),
                Standing::Held { mark, .. } => mark,
                _ => None,
            },
        },
        // A value of the program: the hole is LUS2021 at the end of its
        // statement, with the value unification gave it (`asking/unify.rs`).
        Ok(Held::Free | Held::Linear) | Err(Refusal::Stuck(_)) => {
            Purpose::Hole { owed: owed(check) }
        }
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong.into()),
    };
    let expected = match expected {
        Some(expected) => expected,
        None => {
            let type_ = crate::tokens::checked::unknown_type(check, at_node(node))?;
            check.as_expected(&type_)?
        }
    };
    Ok(crate::asking::unify::unknown_at(check, expected, at_node(node), role)?.1)
}

/// The token for a binder of the call in work given last, asked again:
/// the token the search found, or an unknown where it waits. None where
/// the binder is no token the call asked, which its driver then answers.
pub(crate) fn answered_last(
    check: &mut Elaborator<'_>,
    node: Node,
    parameter: Parameter,
    name: Option<String>,
) -> Elab<Option<Typed>> {
    // A value the search found for it, as the entries of a log.
    let entry = check
        .elaboration
        .context
        .last::<CallInWork>()
        .and_then(|call| {
            let (_, variable) = call
                .standing
                .iter()
                .find(|(position, _)| *position == parameter.position)?;
            let (_, value) = call
                .entries
                .iter()
                .find(|(standing, _)| standing == variable)?;
            Some(*value)
        });
    if let Some(value) = entry {
        return Ok(Some(check.written_typed(value)?));
    }
    let answer = check
        .elaboration
        .context
        .last::<CallInWork>()
        .and_then(|call| {
            call.found
                .as_ref()?
                .iter()
                .find(|(position, _)| *position == parameter.position)
                .cloned()
        });
    match answer {
        None => Ok(None),
        Some((_, crate::tokens::Answer::Held(held))) => written(check, &held).map(Some),
        Some((_, crate::tokens::Answer::Fact(value))) => Ok(Some(check.written_typed(value)?)),
        // A hole the contradiction decides where the call stands, so a
        // step after it reads a token and no unknown; where what its type
        // leaves open is not fixed yet, at the end of the statement or of
        // the definition.
        Some((_, crate::tokens::Answer::Refuted(at))) => {
            let type_ = at.unwrap_or(parameter.expected.type_());
            refuted_arguments(check, node, type_)?;
            let asked = check.as_type(type_)?;
            let (hole, typed) = crate::asking::unify::unknown_at(
                check,
                asked,
                at_node(node),
                Purpose::Hole { owed: None },
            )?;
            if !check.holds_unknown(type_)? {
                crate::search::deciders::contradicted(check, hole, type_, at_node(node))?;
            }
            crate::tokens::checked::checked(check, node, typed, parameter.expected).map(Some)
        }
        Some((_, crate::tokens::Answer::Built)) => {
            crate::walk::statements::block_value(check, node, None, Some(parameter.expected))
                .map(Some)
        }
        Some((_, crate::tokens::Answer::Moved(token, _))) => {
            moved_token(check, node, token, parameter.expected).map(Some)
        }
        Some((_, crate::tokens::Answer::Waits)) => {
            let later = path_index::later(check);
            let stands = later;
            let type_ = parameter.expected.type_();
            let (request, typed) = crate::asking::unify::unknown_at(
                check,
                parameter.expected,
                at_node(node),
                Purpose::Token {
                    name,
                    later,
                    default: match parameter.default {
                        luminus_rules::DefaultShape::Given(default) => Some(default),
                        luminus_rules::DefaultShape::Written
                        | luminus_rules::DefaultShape::Found => None,
                    },
                    mark: parameter.mark,
                },
            )?;
            // A token whose type is not known yet claims what it may come
            // to; a fact is copied, and claims nothing.
            if !is_fact(check, type_)? {
                claimed_by_type(check, type_, request, &stands)?;
            }
            Ok(Some(typed))
        }
    }
}
