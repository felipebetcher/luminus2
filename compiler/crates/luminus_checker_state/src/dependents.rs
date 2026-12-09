//! The locals of the scope by the locals their types, and their values,
//! name: two indices of the scope, each entered when first asked for,
//! and the variables a refinement in force gives a value, read where
//! asked.
//!
//! Time and space: as `Dependents` states.

use crate::checker::{Checker, Stopping};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::TypingReads;
use luminus_rules::Value;
use luminus_structures::Map;

/// The locals of the scope by the locals their types name, and apart by
/// the locals their values name, so that what a part in work is handed,
/// or whether anything beside a variable names it, costs the dependents
/// of that local and not the scope (`dependents_of`). Each index is
/// entered when first asked for, each binder of the scope once, as
/// `Hypotheses` is (`luminus_checker_asking`, `unify.rs`): the binders
/// entered are a prefix of the scope as long as each stands where it
/// stood, and a dependent whose binder left the scope is dropped where it
/// is met. The values are entered only for a question that reads them.
///
/// A variable has no value, but a refinement in force gives it one on
/// the path it holds on, as a `match` on it or a statement that opens it
/// into names does (`luminus_values`, `Readings::refine`), and takes it
/// back where it ends: what such a value names is no entry of the index,
/// which would outlive the path, and is read of the refinements in force
/// at each question (`refined`).
///
/// A type or a value that holds an unknown with no solution yet may come
/// to name more than it names as it is entered: its local is kept apart
/// (`ByLocalNamed::open`) and asked of the local at each question until what it
/// holds is solved, and then entered by what it names. An unknown of a
/// type of one value counts too (`Check::unknown_left`, not
/// `unknown_read`): the question is what is named, and a cast is written
/// "where nothing else in scope names `b`" (`language/theory.md`,
/// Conversion and equality), so a proof that names a local names it, as
/// a proof written does.
///
/// Time: O(the types, or values, of the binders that entered the scope
/// since the last question) to enter, then O(the dependents of one local,
/// the locals kept apart, and, for the values, the refinements in force)
/// for a question. Space: one entry for each
/// local a type or a value of the scope names, and one for each local
/// kept apart.
#[derive(Default)]
pub(crate) struct Dependents {
    types: ByLocalNamed,
    values: ByLocalNamed,
}

/// One index: the binders entered, the dependents by the local they name,
/// and those kept apart.
#[derive(Default)]
struct ByLocalNamed {
    indexed: Vec<u32>,
    // tidy(table): an answer read again: the locals whose types, or values, name a local, read off
    // the mentions as written, which no refinement gives; read while its binder stands (`indexed`),
    // and a local whose type or value holds an unknown not solved yet kept apart (`open`)
    of: Map<luminus_rules::Local, Vec<Dependent>>,
    open: Vec<Dependent>,
}

/// A local whose type or value names another: its binder and its place
/// in the scope.
#[derive(Clone, Copy)]
struct Dependent {
    position: u32,
    binder: u32,
    local: luminus_rules::Local,
}

/// What a dependent names a local through.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Through {
    /// Its type.
    Type,
    /// Its type or its value.
    TypeOrValue,
}

/// What counts as naming the local: what is named as it stands, or that
/// too which an unknown not solved yet may come to name.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Named {
    AsItStands,
    OrMayCome,
}

/// Which of a local the index reads.
#[derive(Clone, Copy)]
enum Read {
    Type,
    Value,
}

/// The locals in scope whose types, or values where `through` says,
/// name `local` as `named` counts, each once with its place in the
/// scope, in the order of the scope (`Dependents`).
pub fn dependents_of(
    check: &mut Checker<'_>,
    local: luminus_rules::Local,
    (through, named): (Through, Named),
) -> Stopping<Vec<(usize, luminus_rules::Local)>> {
    let mut found = Vec::new();
    asked(check, Read::Type, (local, named), &mut found)?;
    if through == Through::TypeOrValue {
        asked(check, Read::Value, (local, named), &mut found)?;
        refined(check, (local, named), &mut found)?;
    }
    found.sort_by_key(|&(position, _)| position);
    found.dedup();
    Ok(found)
}

fn index<'c>(check: &'c mut Checker<'_>, read: Read) -> &'c mut ByLocalNamed {
    match read {
        Read::Type => &mut check.dependents.types,
        Read::Value => &mut check.dependents.values,
    }
}

/// What the index reads of a local: its type, or its value where it has
/// one.
fn of(
    check: &mut luminus_rules::Check<'_>,
    read: Read,
    local: luminus_rules::Local,
) -> Option<Value> {
    match read {
        Read::Type => Some(check.local_type(local)),
        Read::Value => check.converting().local_value(local),
    }
}

/// The dependents of `local` in one index, added to `found`.
fn asked(
    check: &mut Checker<'_>,
    read: Read,
    (local, named): (luminus_rules::Local, Named),
    found: &mut Vec<(usize, luminus_rules::Local)>,
) -> Stopping<()> {
    enter(check, read)?;
    // What was kept apart: asked of the local, or entered once solved.
    let open = std::mem::take(&mut index(check, read).open);
    let mut still_open = Vec::with_capacity(open.len());
    for dependent in open {
        if !standing(index(check, read), dependent) {
            continue;
        }
        let Some(value) = of(&mut check.rules, read, dependent.local) else {
            continue;
        };
        if check.rules.converting().unknown_left(value)?.is_some() {
            let names = match named {
                Named::OrMayCome => check.rules.converting().names_local(value, local)?,
                Named::AsItStands => check.rules.counting().locals_named(value)?.contains(&local),
            };
            if names {
                found.push((dependent.position as usize, dependent.local));
            }
            still_open.push(dependent);
        } else {
            entered(check, read, dependent, value)?;
        }
    }
    index(check, read).open = still_open;
    let index = index(check, read);
    let indexed = &index.indexed;
    if let Some(entered) = index.of.get_mut(&local) {
        entered.retain(|found| indexed.get(found.position as usize) == Some(&found.binder));
        found.extend(
            entered
                .iter()
                .map(|dependent| (dependent.position as usize, dependent.local)),
        );
    }
    Ok(())
}

/// The variables a refinement in force gives a value that names `local`
/// as `named` counts, each with its place in the scope, added to `found`.
/// O(the refinements in force, and the values they give).
fn refined(
    check: &mut Checker<'_>,
    (local, named): (luminus_rules::Local, Named),
    found: &mut Vec<(usize, luminus_rules::Local)>,
) -> Stopping<()> {
    for variable in check.rules.converting().refined_variables() {
        let Some(position) = check.scope.bound_at(variable) else {
            continue;
        };
        let Some(value) = check.rules.converting().local_value(variable) else {
            continue;
        };
        let names = match named {
            Named::OrMayCome => check.rules.converting().names_local(value, local)?,
            Named::AsItStands => check.rules.counting().locals_named(value)?.contains(&local),
        };
        if names {
            found.push((position, variable));
        }
    }
    Ok(())
}

/// Enters the binders of the scope past those the index entered. A
/// variable a refinement in force gives a value is entered as the
/// variable it is (`refined`).
fn enter(check: &mut Checker<'_>, read: Read) -> Stopping<()> {
    let indexed = match read {
        Read::Type => &check.dependents.types.indexed,
        Read::Value => &check.dependents.values.indexed,
    };
    let kept = check.scope.indexed_standing(indexed, |&binder| binder);
    index(check, read).indexed.truncate(kept);
    let refined = match read {
        Read::Type => Vec::new(),
        Read::Value => check.rules.converting().refined_variables(),
    };
    for position in kept..check.scope.entries().len() {
        let entry = &check.scope.entries()[position];
        let (local, binder) = (entry.local, entry.binder);
        index(check, read).indexed.push(binder);
        let dependent = Dependent {
            position: position as u32,
            binder,
            local,
        };
        if refined.contains(&local) {
            continue;
        }
        let Some(value) = of(&mut check.rules, read, local) else {
            continue;
        };
        if check.rules.converting().unknown_left(value)?.is_some() {
            index(check, read).open.push(dependent);
        } else {
            entered(check, read, dependent, value)?;
        }
    }
    Ok(())
}

/// Enters a dependent by the locals `value`, what the index reads of it,
/// names.
fn entered(
    check: &mut Checker<'_>,
    read: Read,
    dependent: Dependent,
    value: Value,
) -> Stopping<()> {
    for named in check.rules.counting().locals_named(value)? {
        index(check, read)
            .of
            .entry(named)
            .or_default()
            .push(dependent);
    }
    Ok(())
}

/// Whether a dependent's binder stands where it was entered.
fn standing(index: &ByLocalNamed, dependent: Dependent) -> bool {
    index.indexed.get(dependent.position as usize) == Some(&dependent.binder)
}
