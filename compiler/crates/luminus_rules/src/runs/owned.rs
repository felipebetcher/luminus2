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
//! A value is dropped when the call that made it ends, in place or as a
//! frame, as its lists are freed. Where the run pauses, the values it
//! owns move into the `Kept` the run is saved in, frozen; each copy of
//! the paused run that is taken up owns a clone of them. So a trial
//! takes a pause up twice from one saved run, and the two change values
//! of their own.
//!
//! A slot is an `Option` of a box, taken out while it is lent and put
//! back after: no borrow of the stacks is alive while the closure runs,
//! a slot lent twice is refused by a panic, and the stack may grow while
//! a value is lent. The module holds no `unsafe`: it reaches the stack
//! through `value_stack` (`runs.rs`).
//!
//! Time: O(1) to make, lend or drop a value, but a pause, which moves
//! the values of the run, and a take up, which clones them: O(their
//! size). Space: the values of the calls in progress.

use std::any::Any;
use std::marker::PhantomData;

use luminus_structures::Shareable;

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

/// A value a slot holds: cloned for each copy of a paused run taken up.
pub(super) trait Slot: Any + Shareable {
    fn cloned(&self) -> Box<dyn Slot>;
    fn lent(&mut self) -> &mut dyn Any;
}

impl<T: Any + Shareable + Clone> Slot for T {
    fn cloned(&self) -> Box<dyn Slot> {
        Box::new(self.clone())
    }

    fn lent(&mut self) -> &mut dyn Any {
        self
    }
}

/// The values a paused run owns, frozen in its `Kept`, in the order
/// of its entries.
pub(super) struct Frozen(pub(super) Vec<Box<dyn Slot>>);

impl<'frame, T: Any + Shareable + Clone> Owned<'frame, T> {
    /// `value`, owned by the call `run` runs.
    pub fn new(run: Run<'_, 'frame>, value: T) -> Self {
        Owned {
            index: value_stack(run, |stack| stack.make_owned(Box::new(value))),
            frame: PhantomData,
            invariant: PhantomData,
        }
    }

    /// `change` given the value, which it reads and writes in place.
    ///
    /// # Panics
    ///
    /// Where `change` reaches this value again.
    pub fn with<R>(self, run: Run<'_, '_>, change: impl FnOnce(&mut T) -> R) -> R {
        let mut slot = value_stack(run, |stack| {
            stack
                .slot(self.index)
                .take()
                .expect("an owned value is lent once at a time")
        });
        let result = {
            let value = slot
                .lent()
                .downcast_mut::<T>()
                .expect("an owned value is read as its type");
            change(value)
        };
        value_stack(run, |stack| *stack.slot(self.index) = Some(slot));
        result
    }

    /// A clone of the value.
    pub fn get(self, run: Run<'_, '_>) -> T {
        self.with(run, |value| value.clone())
    }
}
