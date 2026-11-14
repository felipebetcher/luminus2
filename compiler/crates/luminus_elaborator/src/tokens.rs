//! The search for a token a call leaves out, at its base
//! (`language/tokens.md`, The search for tokens): where an `Access` at an
//! address is asked, the innermost local in scope that is an `Access` at
//! that address, taken as it is, its content and part what the asked
//! type leaves open. A token taken before is older than the one its call
//! gave back, so the innermost is the one in hand; one the program used
//! up with nothing given back is found and refused by the count of uses.
//!
//! Not here, and the search's (phase 24): a cut or a mend, a part split
//! or joined, `Frozen`, a shell, the same address by decided equality,
//! and a content forgotten where `.Uninitialized` is asked.
//!
//! Time: O(the locals in scope), each one comparison of two addresses as
//! they stand, then one fit.

use luminus_kernel::{Shape, Value};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab};
use crate::library::Name;

/// Fills the unknown of a token whose type is an `Access`, with the local,
/// or the field at any depth of a local that is a record or a tuple,
/// that holds the access at its address, the innermost first; the local
/// and the path of fields, where it did.
pub(crate) fn found(
    check: &mut Ck<'_>,
    unknown: Unknown,
    type_: Value<Unknown>,
) -> Elab<Option<(luminus_kernel::Local<Unknown>, Vec<u32>)>> {
    let Some(asked) = access_at(check, type_)? else {
        return Ok(None);
    };
    let locals: Vec<Value<Unknown>> = check
        .run()
        .scope
        .iter()
        .rev()
        .map(|entry| entry.local)
        .collect();
    for local in locals {
        let Value::Local(variable) = local else {
            continue;
        };
        // The local, then its fields, each a record met once on the way.
        let mut work = vec![(local, check.local_type(variable), Vec::new(), Vec::new())];
        while let Some((value, held, path, inside)) = work.pop() {
            if let Some(at) = access_at(check, held)? {
                if !check.converts_as_it_stands(at, asked)? {
                    continue;
                }
                let trial = crate::elaboration::attempt(check);
                let fits = check.fits(held, type_);
                if fits.is_ok() && check.solve_to(unknown, value, None)?.is_ok() {
                    crate::elaboration::keep(check, trial);
                    return Ok(Some((variable, path)));
                }
                crate::elaboration::give_up(check, trial);
                continue;
            }
            let Ok(Some((fields, _))) = crate::expression::field_signs(check, held) else {
                continue;
            };
            let head = crate::unify::head_of(check, held)?;
            if head.is_some() && inside.contains(&head) {
                continue;
            }
            let mut inside = inside;
            inside.push(head);
            let Some(mut telescope) = fields.telescope else {
                continue;
            };
            let mut inner = Vec::with_capacity(fields.count);
            for field in 0..fields.count {
                let field_type = check.parameter(&telescope)?;
                let field_value = check.field_of(value, field as u32)?;
                check.give(&mut telescope, field_value)?;
                let mut deeper = path.clone();
                deeper.push(field as u32);
                inner.push((field_value, field_type, deeper, inside.clone()));
            }
            // The fields in their order, the first popped first.
            work.extend(inner.into_iter().rev());
        }
    }
    Ok(None)
}

/// The content the innermost access in scope at an address holds, a
/// local or a field of one, as `found` reads them; none where none is.
pub(crate) fn held_at(check: &mut Ck<'_>, address: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
    let locals: Vec<Value<Unknown>> = check
        .run()
        .scope
        .iter()
        .rev()
        .map(|entry| entry.local)
        .collect();
    for local in locals {
        let Value::Local(variable) = local else {
            continue;
        };
        let mut work = vec![(check.local_type(variable), Vec::new())];
        while let Some((held, inside)) = work.pop() {
            if let Some((at, content)) = access_parts(check, held)? {
                if check.converts_as_it_stands(at, address)? {
                    return Ok(Some(content));
                }
                continue;
            }
            let Ok(Some((fields, _))) = crate::expression::field_signs(check, held) else {
                continue;
            };
            let head = crate::unify::head_of(check, held)?;
            if head.is_some() && inside.contains(&head) {
                continue;
            }
            let mut inside = inside;
            inside.push(head);
            let Some(mut telescope) = fields.telescope else {
                continue;
            };
            let mut inner = Vec::with_capacity(fields.count);
            for _ in 0..fields.count {
                let field_type = check.parameter(&telescope)?;
                check.bind(&mut telescope)?;
                inner.push((field_type, inside.clone()));
            }
            work.extend(inner.into_iter().rev());
        }
    }
    Ok(None)
}

/// The address and the content of an `Access`; none for any other type.
fn access_parts(
    check: &mut Ck<'_>,
    type_: Value<Unknown>,
) -> Elab<Option<(Value<Unknown>, Value<Unknown>)>> {
    let Some(at) = access_at(check, type_)? else {
        return Ok(None);
    };
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(_, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    if arguments.count() < 3 {
        return Ok(None);
    }
    Ok(Some((at, check.argument_at(arguments, 2)?)))
}

/// The address of an `Access`; none for any other type.
fn access_at(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<Option<Value<Unknown>>> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(of, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(None);
    };
    let Some(block) = of.block else {
        return Ok(None);
    };
    let Some((home, access)) = check
        .run_mut()
        .library_member_in(Name::Access, std::sync::Arc::as_ptr(block) as usize)
    else {
        return Ok(None);
    };
    if access != of.member || !std::sync::Arc::ptr_eq(home, block) || arguments.count() < 2 {
        return Ok(None);
    }
    Ok(Some(check.argument_at(arguments, 1)?))
}
