//! The values a run's frames own across an `.await`: `Owned`, an entry
//! of the value stack of the thread, among the lists (`lists.rs`), so a
//! call's lists and values are freed to one mark.
//!
//! A frame is `Copy`, so it owns nothing: a value that is not `Copy`
//! and is kept across an `.await` (a map, a polynomial, the state of a
//! walk) is owned by the run, and the frame holds its handle, the index
//! of its entry counted from the floor of the run. The value is changed in
//! place, lent to a closure (`with`), which cannot wait.
//!
//! What the types force, through the lifetime `'frame` of the call that
//! made it, as for a list: a call cannot return a value it owns, nor
//! store it where its caller keeps one, nor hand it to a nested run
//! (`HoldsNoValues`). A call hands it down to the calls it awaits.
//!
//! The value is written on the data stack, as its type, and its entry
//! keeps its `Kind`: how to drop it and how to move it out. The handle
//! is `Owned<T>`, so it is read as its type with no test, as a list's
//! items are. A value is dropped when the call that made it ends, in
//! place or as a frame, as its lists are freed. Where the run pauses,
//! the values it owns move out into the `Kept` the run is saved in,
//! frozen; each copy of the paused run that is taken up owns a clone of
//! them, written on its stack. So a trial takes a pause up twice from
//! one saved run, and the two change values of their own.
//!
//! A value lent to a closure is marked so in its entry: a second loan
//! panics, so no two `&mut` reach it. The data stack's chunks never move,
//! so the stack may grow while a value is lent, and no write reaches
//! it: what the closure frees was made after it.
//!
//! Time: O(1) to make, lend or drop a value, but a pause, which moves
//! the values of the run, and a take up, which clones them: O(their
//! size). Space: the values of the calls in progress.

use std::any::Any;
use std::marker::PhantomData;

use luminus_structures::Shareable;

use super::lists::ValueStack;
use super::{HoldsNoValues, Run, value_stack};

/// A value of `T` owned by the run, made by the call of lifetime
/// `'frame`: what a frame keeps across an `.await` of a value that is
/// not `Copy`.
///
/// It is invariant in `T`, as a list is.
pub struct Owned<'frame, T> {
    index: u32,
    frame: PhantomData<&'frame ()>,
    invariant: PhantomData<fn(T) -> T>,
}

impl<T> Clone for Owned<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Owned<'_, T> {}

impl<T> std::fmt::Debug for Owned<'_, T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "Owned({})", self.index)
    }
}

impl<T> !HoldsNoValues for Owned<'_, T> {}

/// What the stack does with an owned value whose type it does not name:
/// drop it, or move it out where the run pauses.
#[derive(Debug)]
pub(super) struct Kind {
    /// Drops the value at the address.
    pub(super) drop: unsafe fn(*mut u8),
    /// Moves the value at the address out, frozen.
    pub(super) freeze: unsafe fn(*mut u8) -> Box<dyn Slot>,
}

impl Kind {
    fn of<T: Any + Shareable + Send + Clone>() -> &'static Kind {
        const {
            &Kind {
                drop: drop_value::<T>,
                freeze: freeze_value::<T>,
            }
        }
    }
}

/// # Safety
///
/// A `T` is written at `at`, and is not read again.
unsafe fn drop_value<T>(at: *mut u8) {
    // SAFETY: as the function says.
    unsafe { at.cast::<T>().drop_in_place() }
}

/// # Safety
///
/// As `drop_value`.
unsafe fn freeze_value<T: Any + Shareable + Send + Clone>(at: *mut u8) -> Box<dyn Slot> {
    // SAFETY: as the function says.
    Box::new(unsafe { at.cast::<T>().read() })
}

/// A value a paused run owns: cloned onto the stack for each copy of the
/// run taken up.
pub(super) trait Slot: Any + Shareable + Send {
    fn restore(&self, stack: &mut ValueStack);
}

impl<T: Any + Shareable + Send + Clone> Slot for T {
    fn restore(&self, stack: &mut ValueStack) {
        stack.make_owned(self.clone(), Kind::of::<T>());
    }
}

/// The values a paused run owns, frozen in its `Kept`, in the order
/// of its entries.
pub(super) struct Frozen(pub(super) Vec<Box<dyn Slot>>);

impl<'frame, T: Any + Shareable + Send + Clone> Owned<'frame, T> {
    /// `value`, owned by the call `run` runs.
    #[inline]
    pub fn new(run: Run<'_, 'frame>, value: T) -> Self {
        Owned {
            index: value_stack(run, |stack| stack.make_owned(value, Kind::of::<T>())),
            frame: PhantomData,
            invariant: PhantomData,
        }
    }

    /// `change` given the value, which it reads and writes in place.
    ///
    /// # Panics
    ///
    /// Where `change` reaches this value again.
    #[inline]
    pub fn with<R>(self, run: Run<'_, '_>, change: impl FnOnce(&mut T) -> R) -> R {
        let at = value_stack(run, |stack| stack.lend(self.index));
        // SAFETY: the entry of this handle holds a `T` at `at`, made by
        // `new` for this `T` (the handle is invariant in it), alive while
        // the call that made it runs, which is while the handle is used.
        // No other reference reaches it while it is lent.
        let result = change(unsafe { &mut *at.cast::<T>() });
        value_stack(run, |stack| stack.give_back(self.index));
        result
    }

    /// A clone of the value.
    pub fn get(self, run: Run<'_, '_>) -> T {
        self.with(run, |value| value.clone())
    }
}
