//! Whether a waiting call gives back what it froze when it returns: where
//! its result holds no borrow, nothing it froze is reachable once it
//! returns, so its region is given back to where it stood when the call
//! began (`Regions::give_back`). A result that holds a borrow may hold a
//! slice frozen by the call, and then nothing is given back: what the
//! call froze is freed with the call that gives back around it, or with
//! the run.
//!
//! The answer is the types': `HoldsNoBorrow` is an auto trait, so a type
//! holds no borrow where none of its parts is a reference, and the
//! executor reads it by specialization (`GivesBack`). It is private to
//! this crate and `unsafe`, so no other crate implements it, and its
//! only impls are the negative ones of the references: whether a type
//! holds a borrow follows its parts alone and never its lifetimes, which
//! is what makes the specialization sound (a specialization that read a
//! lifetime would be chosen after lifetimes are erased).
//!
//! Why the result is the only way out: a call's frames hold only `Copy`
//! and `Shareable` data, so no cell and no `&mut` of its caller; the
//! run's state is `'static`; what rules share is typed outside the run,
//! so it cannot name `'run`; and a nested run freezes in its own region.
//! What a caller holds was frozen before the call began, below the mark.
//! An append in place (`Region::with`) to a caller's slice writes above
//! the mark, into the callee's room, and is given back with it: the
//! caller's slice does not reach it.
//!
//! A pointer (`*const T`, `NonNull<T>`) holds no borrow by this rule: a
//! `Vec` returned gives back. A pointer into the region is read only by
//! `unsafe` code, which only the listed files of the executor and the
//! structures may write.

/// No part of the type is a reference. Private, `unsafe` and
/// implemented by no type by hand: only the auto rule decides it.
///
/// # Safety
///
/// A type implements it only where no value of it reaches the region of
/// a run: the auto rule, with the references refused, is the one impl.
#[rustc_specialization_trait]
pub(crate) unsafe auto trait HoldsNoBorrow {}

impl<T: ?Sized> !HoldsNoBorrow for &T {}
impl<T: ?Sized> !HoldsNoBorrow for &mut T {}

/// Whether a call that returns a `Self` gives back what it froze.
pub(crate) trait GivesBack {
    fn gives_back() -> bool;
}

impl<T> GivesBack for T {
    #[inline(always)]
    default fn gives_back() -> bool {
        false
    }
}

impl<T: HoldsNoBorrow> GivesBack for T {
    #[inline(always)]
    fn gives_back() -> bool {
        true
    }
}
