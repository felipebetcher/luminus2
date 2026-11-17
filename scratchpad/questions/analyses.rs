//! What a valid program promises beside its types. Each promise is
//! written once, over the parts every construct says it has: it names
//! no construct, and a construct names no promise.

use crate::core::definitions::Definition;
use crate::core::sorts::SortValue;
use crate::core::*;
use crate::engine::*;
use crate::question;
use std::rc::Rc;

question!(/// How often a term uses each of the binders around it.
    Used<T> { term: T } -> Rc<Vec<Often>>);
question!(/// Whether a definition ends.
    Ends<D> { definition: D } -> ());
question!(/// Whether a definition is a valid one.
    Accepted<D> { definition: D } -> ());

/// How often a value is used where a term runs.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Often { Never, Once, More, Uneven }

fn both(first: Often, second: Often) -> Often {
    match (first, second) {
        (Often::Never, other) | (other, Often::Never) => other,
        _ => Often::More,
    }
}
fn added(total: &mut Vec<Often>, counts: &[Often]) {
    if total.len() < counts.len() {
        total.resize(counts.len(), Often::Never);
    }
    for (total, count) in total.iter_mut().zip(counts) {
        *total = both(*total, *count);
    }
}
/// The uses of two alternatives: of each binder, what both say, or
/// uneven where they differ.
fn either(mut first: Vec<Often>, second: Vec<Often>) -> Vec<Often> {
    let most = first.len().max(second.len());
    first.resize(most, Often::Never);
    for (at, count) in first.iter_mut().enumerate() {
        if *count != second.get(at).copied().unwrap_or(Often::Never) {
            *count = Often::Uneven;
        }
    }
    first
}

/// The uses of a term are those of its parts: summed where the parts
/// run one after the other, agreed where one of them runs, many where
/// a part runs later, none where it is a type. A binder that holds its
/// parameter once has it used exactly once.
fn used(question: Used<Known>) -> Got<Rc<Vec<Often>>> {
    let term = question.term.0;
    if let Some(variable) = ask(AsVariable { term })? {
        let mut counts = vec![Often::Never; variable as usize + 1];
        counts[variable as usize] = Often::Once;
        return Ok(Rc::new(counts));
    }
    let mut total = Vec::new();
    let mut alternatives: Option<Vec<Often>> = None;
    for part in ask(Parts { term })?.iter() {
        if part.role == Role::Type {
            continue;
        }
        let mut counts = (*ask(Used { term: part.term })?).clone();
        if let Some(bind) = part.binds {
            let own = if counts.is_empty() { Often::Never } else { counts.remove(0) };
            if bind.mark == Mark::Once && own != Often::Once {
                return Err(Stop::Wrong("a value held once is not used exactly once"));
            }
        }
        match part.role {
            Role::Runs => added(&mut total, &counts),
            Role::Later => {
                // what a function reads of the binders around it, it
                // reads each time it is called
                for count in &mut counts {
                    if *count != Often::Never {
                        *count = Often::More;
                    }
                }
                added(&mut total, &counts);
            }
            Role::Alternative => alternatives = Some(match alternatives { None => counts, Some(before) => either(before, counts) }),
            Role::Type => {}
        }
    }
    if let Some(alternatives) = alternatives {
        added(&mut total, &alternatives);
    }
    Ok(Rc::new(total))
}

/// How a binder around a term stands to the parameter of its definition.
#[derive(Clone, Copy, PartialEq)]
enum Standing { Other, Parameter, Smaller }

/// A definition ends where each definition it mentions ends, and it
/// calls itself only on what is smaller than its parameter. Two that
/// mention each other ask this of each other: the engine cuts the cycle.
fn ends(question: Ends<&Entry<Definition>>) -> Got<()> {
    walked(question.definition.body, question.definition.piece, &[], true)
}
fn walked(term: Piece, own: Piece, around: &[Standing], outermost: bool) -> Got<()> {
    if let Some(mentioned) = ask(AsMention { term })? {
        if mentioned == own {
            return Err(Stop::Wrong("a definition calls itself on what is not smaller than its parameter"));
        }
        return ask(Ends { definition: mentioned });
    }
    if let Some((function, argument)) = ask(AsCall { term })?
        && ask(AsMention { term: function })? == Some(own)
    {
        let on = ask(AsVariable { term: argument })?.and_then(|variable| around.get(variable as usize));
        return match on {
            Some(Standing::Smaller) => Ok(()),
            _ => Err(Stop::Wrong("a definition calls itself on what is not smaller than its parameter")),
        };
    }
    for part in ask(Parts { term })?.iter() {
        let Some(bind) = part.binds else {
            walked(part.term, own, around, false)?;
            continue;
        };
        let standing = if outermost && part.role == Role::Later {
            Standing::Parameter
        } else {
            let of = match bind.smaller_than {
                Some(of) => ask(AsVariable { term: of })?.and_then(|variable| around.get(variable as usize)),
                None => None,
            };
            match of {
                Some(Standing::Parameter | Standing::Smaller) => Standing::Smaller,
                _ => Standing::Other,
            }
        };
        let mut inside = vec![standing];
        inside.extend_from_slice(around);
        walked(part.term, own, &inside, false)?;
    }
    Ok(())
}

/// A definition is valid where its type is a type, its body has it,
/// each value is used as its binder holds it, and it ends.
fn accepted(question: Accepted<&Entry<Definition>>) -> Got<()> {
    let definition = question.definition;
    let nothing = make(Nothing);
    let context = make(Context { environment: nothing, types: nothing, depth: 0 });
    ask(Check { term: definition.type_, expected: make(SortValue), context })?;
    let type_ = ask(Value { term: definition.type_, environment: nothing })?;
    ask(Check { term: definition.body, expected: type_, context })?;
    ask(Used { term: definition.body })?;
    ask(Ends { definition })
}

pub fn rules() -> Set { set((used, ends, accepted)) }
