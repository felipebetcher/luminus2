//! `Full(content)`: what a read asks of the cell it reads
//! (`language/proofs.md`, `Full`; `language/memory.md`, `Access`).
//!
//! A hole of `Full(content)` is decided at the end of its statement, a
//! stage of `unify.rs`: where the content, read at its weak head, is
//! `.Initialized(v)`, the hole is the one constructor of `Full` at `v`,
//! its field `filled: Filled(v)` the one value its type has where the
//! layout of the type of `v` computes it (a value of a type that holds no
//! array is filled: `Filled` comes to a tuple of `Unit`). A content
//! `.Uninitialized`, and one whose value is not shown filled, is
//! LUS4005. The kernel checks the term written as any term.
//!
//! The steps of the contents of an array and `Filled` at an array are
//! the array's: an array is a value, and a list of cells, in the phase
//! that makes it one.
//!
//! Time: O(1) beside the weak heads of the type and of the content, and
//! the value of `Filled`, O(its fields).

use luminus_kernel::{Shape, Value};
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab};
use crate::library::Name;

/// What a hole of `Full` comes to.
pub(crate) enum Decided {
    /// The type is no `Full`.
    Other,
    /// Solved.
    Full,
    /// The content is not full, or not shown full.
    NotFull,
}

/// Decides an unknown whose type is `Full(content)`.
pub(crate) fn full(check: &mut Ck<'_>, unknown: Unknown, type_: Value<Unknown>) -> Elab<Decided> {
    let now = check.run().statement_index;
    let Some((full_block, full)) = check.run_mut().library_member(Name::Full, Some(now)) else {
        return Ok(Decided::Other);
    };
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(asked, Some(arguments)), _) = check.shape(weak)? else {
        return Ok(Decided::Other);
    };
    if asked.member != full
        || !asked
            .block
            .is_some_and(|block| std::sync::Arc::ptr_eq(block, full_block))
    {
        return Ok(Decided::Other);
    }
    if arguments.count() != 2 {
        return Ok(Decided::Other);
    }
    let held = check.argument_at(arguments, 0)?;
    let content = check.argument_at(arguments, 1)?;
    let Some((content_block, content_member)) =
        check.run_mut().library_member(Name::Content, Some(now))
    else {
        return Ok(Decided::Other);
    };
    let initialized = check
        .run()
        .constructors(Some(content_block), content_member)
        .and_then(|constructors| constructors.get(1))
        .map(|constructor| constructor.member);
    // A content that waits is decided when what fixes it is found.
    if check.waits_on(content)?.is_some() {
        return Ok(Decided::Other);
    }
    let weak = check.weak_head(content)?;
    let value = match check.shape(weak)? {
        (Shape::Rigid(written, Some(fields)), _)
            if Some(written.member) == initialized
                && written
                    .block
                    .is_some_and(|block| std::sync::Arc::ptr_eq(block, content_block))
                && fields.count() == 2 =>
        {
            check.argument_at(fields, 1)?
        }
        _ => return Ok(Decided::NotFull),
    };
    // `Filled(v)`, and its one value where it has one.
    let Some((filled_block, filled)) = check.run_mut().library_member(Name::Filled, Some(now))
    else {
        return Ok(Decided::Other);
    };
    let filled = check.run_mut().import(filled_block, filled);
    let filled = check.member_at(filled, &[held, value])?;
    let Ok(Some(proof)) = check.one_value(filled) else {
        return Ok(Decided::NotFull);
    };
    let Some(constructor) = check
        .run()
        .constructors(Some(full_block), full)
        .and_then(|constructors| constructors.first())
        .map(|constructor| constructor.member)
    else {
        return Ok(Decided::Other);
    };
    let constructor = check.run_mut().import(full_block, constructor);
    let built = check.member_at(constructor, &[held, value, proof])?;
    Ok(match check.solve_to(unknown, built, None)? {
        Ok(()) => Decided::Full,
        Err(_) => Decided::NotFull,
    })
}
