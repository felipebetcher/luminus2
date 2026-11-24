//! The design's `Solution::shape` as an instrument of the engine's
//! prototype (`luminus_structures::prototype`), not part of the compiler.
//!
//! A value of a hole is read at its weak head, a hole at its head not
//! read through and a call of a member of the block in work not unfolded
//! (its body is a fact of the block, which a member's attempt waits on).
//! The head it stops at is, by the design:
//! - a hole mentioned with nothing applied: `Hole`;
//! - a hole or a kind hole at the head of more: `Waits`;
//! - a constructor or a type former applied, a tuple, a sort, a function
//!   type, a tuple type, a function, a number, a proof, a variable with
//!   applications and projections: `Head`, by what tells two apart;
//! - a call stuck, a variable a `match` or a statement takes apart, a
//!   join point, a cast: `Other`.

use luminus_rules::{Refusal, Value as RuleValue, region, waits};
use luminus_structures::prototype::{self, Kind};

use crate::World;
use crate::features::Here;
use crate::holes::{Holes, Solution, Solved};
use crate::values::{Elimination, Head, Node, Source, Value};

/// Records the shape of `solved` in the run of the prototype, once.
#[waits]
pub fn record_shape<'w, 'b>(solved: Solved, world: &'w World<'b>) -> Result<(), Refusal> {
    if !prototype::in_run() {
        return Ok(());
    }
    let word = <u64 as RuleValue>::of(solved.id());
    if prototype::has_shape(word) {
        return Ok(());
    }
    let (kind, key, text) = match world.solution(solved) {
        Solution::Hole(_) => (Kind::Hole, "hole".to_owned(), String::new()),
        Solution::Kind(kind) => (Kind::Head, format!("kind {kind:?}"), String::new()),
        Solution::Scoped(term, scope) => {
            let at = world.asked_at(scope, term);
            let Ok(value) = crate::features::evaluated(at, (at.context, term), world).await else {
                prototype::shape(word, Kind::Other, "not read".to_owned(), String::new());
                return Ok(());
            };
            let here = Here::new(world, at).in_run(region().await);
            let reader = here.reader();
            let store = reader.store();
            let mut head = value;
            let mut unread = false;
            loop {
                let opens = match store.node_as_it_stands(head) {
                    Node::Waits {
                        head: Head::Global(global, _),
                        ..
                    } => !matches!(global.source, Source::Work | Source::Written),
                    Node::Waits { .. } => true,
                    _ => false,
                };
                if !opens {
                    break;
                }
                match reader.open_where(head, Holes::Require).await {
                    Ok(Some(next)) => head = next,
                    Ok(None) => break,
                    Err(_) => {
                        unread = true;
                        break;
                    }
                }
            }
            let (kind, key) = if unread {
                (Kind::Other, "not read".to_owned())
            } else if reader.as_equality(head).is_some() {
                (Kind::Head, "equality".to_owned())
            } else {
                classified(world, head)
            };
            (kind, key, world.written(head, 0, 4))
        }
    };
    prototype::shape(word, kind, key, text);
    Ok(())
}

/// The design's shape of `value`, a value read at its weak head as
/// `record_shape` reads it, and its head by content.
fn classified(world: &World<'_>, value: Value) -> (Kind, String) {
    let store = &world.store;
    let global = |global: crate::values::Global| {
        let source = match global.source {
            Source::Work | Source::Written => "w".to_owned(),
            Source::Imported(held) => format!("i{held:?}"),
        };
        format!("{source}.{}", global.member.index())
    };
    match store.node_as_it_stands(value) {
        Node::Sort { class, .. } => (Kind::Head, format!("sort {class:?}")),
        // Its kind is a part: one no one wrote the block decides.
        Node::FunctionType { .. } => (Kind::Head, "function type".to_owned()),
        Node::Function { .. } => (Kind::Head, "lambda".to_owned()),
        Node::TupleType(_) => (Kind::Head, "tuple type".to_owned()),
        Node::Tuple(fields) => (Kind::Head, format!("tuple {}", store.list(fields).len())),
        Node::Rigid {
            global: rigid,
            arguments,
            ..
        } => (
            Kind::Head,
            format!("rigid {} /{}", global(rigid), store.list(arguments).len()),
        ),
        Node::Proof { .. } => (Kind::Head, "proof".to_owned()),
        Node::Ap { .. } => (Kind::Head, "ap".to_owned()),
        Node::Family(_) => (Kind::Head, "family".to_owned()),
        Node::Natural { magnitude, .. } => (Kind::Head, format!("natural {magnitude:?}")),
        Node::Offset { by, .. } => (Kind::Head, format!("offset {by:?}")),
        Node::Allocated { part, .. } => (Kind::Head, format!("allocated {part}")),
        Node::Word {
            negative,
            magnitude,
            ..
        } => (Kind::Head, format!("word {negative} {magnitude:?}")),
        Node::Waits { head, spine } => {
            let eliminations = store.eliminations(spine);
            let shapes: Vec<String> = eliminations
                .iter()
                .map(|elimination| match elimination {
                    Elimination::Apply(arguments) => format!("({})", store.list(*arguments).len()),
                    Elimination::Project(field) => format!(".{field}"),
                    Elimination::Field { field, .. } => format!("->{field}"),
                    Elimination::Match(_) => "match".to_owned(),
                    Elimination::Take(_) => "take".to_owned(),
                })
                .collect();
            let taken_apart = eliminations.iter().any(|elimination| {
                matches!(elimination, Elimination::Match(_) | Elimination::Take(_))
            });
            match head {
                Head::Hole { .. } | Head::KindHole { .. } => (Kind::Waits, "waits".to_owned()),
                Head::Variable(level) if !taken_apart => {
                    (Kind::Head, format!("variable {level} {}", shapes.join("")))
                }
                Head::Variable(_) => (Kind::Other, "a variable taken apart".to_owned()),
                Head::Global(called, _) => (
                    Kind::Other,
                    match (called.source, eliminations.is_empty()) {
                        (Source::Work | Source::Written, _) => {
                            "a call of the block in work".to_owned()
                        }
                        (Source::Imported(_), true) => {
                            format!("a definition not applied {}", global(called))
                        }
                        (Source::Imported(_), false) => {
                            format!("a call that does not open {}", global(called))
                        }
                    },
                ),
                Head::Join(_) => (Kind::Other, "a join point".to_owned()),
                Head::Cast(_) => (Kind::Other, "a cast".to_owned()),
                Head::Repeated(_) => (Kind::Other, "repeated".to_owned()),
                Head::Moved(_) => (Kind::Other, "moved".to_owned()),
            }
        }
    }
}
