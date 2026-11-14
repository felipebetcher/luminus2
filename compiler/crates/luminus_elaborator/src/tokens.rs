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

/// Fills the unknown of a token whose type is an `Access`, with the local
/// that holds the access at its address; the local, where it did.
pub(crate) fn found(
    check: &mut Ck<'_>,
    unknown: Unknown,
    type_: Value<Unknown>,
) -> Elab<Option<luminus_kernel::Local<Unknown>>> {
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
        let held = check.local_type(variable);
        let Some(at) = access_at(check, held)? else {
            continue;
        };
        if !check.converts_as_it_stands(at, asked)? {
            continue;
        }
        let trial = crate::elaboration::attempt(check);
        let fits = check.fits(held, type_);
        if fits.is_ok() && check.solve_to(unknown, local, None)?.is_ok() {
            crate::elaboration::keep(check, trial);
            return Ok(Some(variable));
        }
        crate::elaboration::give_up(check, trial);
    }
    Ok(None)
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
