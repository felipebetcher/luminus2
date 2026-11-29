//! The locals of the scope by the locals their types name: an index of
//! the scope, entered when first asked for.
//!
//! Time and space: as `Dependents` states.

use crate::state::elaboration::{Elab, Elaborator};
use luminus_rules::Value;
use luminus_structures::Map;

/// The locals of the scope by the locals their types name, so that what
/// a part in work is handed costs the dependents of what it hands and not
/// the scope (`handed_locals`). Entered when first asked for, each binder
/// of the scope once, as `Hypotheses` is (`asking/unify.rs`): `indexed` is the
/// binders entered, a prefix of the scope as long as each stands where it
/// stood, and a dependent whose binder left the scope is dropped where
/// it is met.
///
/// Time: O(the types of the binders that entered the scope since the
/// last question) to enter, then O(the dependents of one local) for a
/// question. Space: one entry for each local a type of the scope names.
#[derive(Default)]
pub(crate) struct Dependents {
    indexed: Vec<u32>,
    of: Map<luminus_rules::Local, Vec<Dependent>>,
}

/// A local whose type names another: its binder and its place in the
/// scope.
#[derive(Clone, Copy)]
struct Dependent {
    position: u32,
    binder: u32,
    local: luminus_rules::Local,
}

/// The locals in scope whose types name `local`, each with its place in
/// the scope (`Dependents`).
pub(crate) fn dependents_of(
    check: &mut Elaborator<'_>,
    local: luminus_rules::Local,
) -> Elab<Vec<(usize, luminus_rules::Local)>> {
    let run = &mut check.elaboration;
    let kept = run.indexed_standing(&run.dependents.indexed, |&binder| binder);
    run.dependents.indexed.truncate(kept);
    for position in kept..check.elaboration.scope.len() {
        let entry = &check.elaboration.scope[position];
        let (value, binder) = (entry.local, entry.binder);
        check.elaboration.dependents.indexed.push(binder);
        let Value::Local(dependent) = value else {
            continue;
        };
        let type_ = check.local_type(dependent);
        for named in check.locals_named(type_)? {
            let found = Dependent {
                position: position as u32,
                binder,
                local: dependent,
            };
            check
                .elaboration
                .dependents
                .of
                .entry(named)
                .or_default()
                .push(found);
        }
    }
    let run = &mut check.elaboration;
    let indexed = &run.dependents.indexed;
    let Some(found) = run.dependents.of.get_mut(&local) else {
        return Ok(Vec::new());
    };
    found.retain(|found| indexed.get(found.position as usize) == Some(&found.binder));
    Ok(found
        .iter()
        .map(|found| (found.position as usize, found.local))
        .collect())
}
