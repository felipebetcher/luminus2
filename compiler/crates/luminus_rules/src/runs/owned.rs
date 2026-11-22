//! The values a run's frames own across an `.await`: `Owned`, on the
//! owned stack of the thread, beside the value stack (`lists.rs`).
//!
//! A frame is `Copy`, so it owns nothing: a value that is not `Copy`
//! and is kept across an `.await` (a map, a polynomial, the state of a
//! walk) is owned by the run, and the frame holds its handle, the index
//! of its slot counted from the floor of the run. The value is changed in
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
//! through `owned_stack` (`runs.rs`).
//!
//! Time: O(1) to make, lend or drop a value, but a pause, which moves
//! the values of the run, and a take up, which clones them: O(their
//! size). Space: the values of the calls in progress.

use std::any::Any;
use std::marker::PhantomData;

use luminus_structures::{Boxed, Kept, Shareable};

use super::{HoldsNoValues, Run, owned_stack};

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
trait Slot: Any + Shareable {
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

/// The values a paused run owns, frozen in its `Kept`.
pub(super) struct Frozen(Vec<Box<dyn Slot>>);

/// The slots of the runs of a thread.
pub(super) struct OwnedStack {
    slots: Vec<Option<Box<dyn Slot>>>,
    /// Where the run in work starts.
    pub(super) floor: usize,
}

impl OwnedStack {
    pub(super) const fn new() -> Self {
        OwnedStack {
            slots: Vec::new(),
            floor: 0,
        }
    }

    /// How many values are owned on this thread, by every run.
    pub(super) fn alive(&self) -> usize {
        self.slots.len()
    }

    /// How many values the run in work owns: where a call begins.
    pub(super) fn mark(&self) -> u32 {
        u32::try_from(self.slots.len() - self.floor).expect("fewer owned values than 2^32")
    }

    /// Drops the values made from `mark` on.
    pub(super) fn free(&mut self, mark: u32) {
        self.slots.truncate(self.floor + mark as usize);
    }

    /// The values of the run in work, moved into `kept`: none where it
    /// owns none.
    pub(super) fn save(&mut self, kept: &Kept) -> Option<Boxed<Frozen>> {
        if self.slots.len() == self.floor {
            return None;
        }
        let values = self
            .slots
            .drain(self.floor..)
            .map(|slot| slot.expect("no value is lent where a run pauses"))
            .collect();
        Some(Boxed::new(Frozen(values), kept))
    }

    /// A clone of the values `saved` froze, owned by the run in work.
    pub(super) fn restore(&mut self, kept: &Kept, saved: Option<Boxed<Frozen>>) {
        if let Some(saved) = saved {
            let Frozen(values) = saved.read(kept);
            self.slots
                .extend(values.iter().map(|value| Some((**value).cloned())));
        }
    }
}

/// The values a paused run owns: frozen in its `Kept`, or none.
pub(super) type Saved = Option<Boxed<Frozen>>;

impl<'frame, T: Any + Shareable + Clone> Owned<'frame, T> {
    /// `value`, owned by the call `run` runs.
    pub fn new(run: Run<'_, 'frame>, value: T) -> Self {
        let owned = owned_stack(run, |stack| {
            let index = stack.mark();
            stack.slots.push(Some(Box::new(value)));
            index
        });
        Owned {
            index: owned,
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
        let mut slot = owned_stack(run, |stack| {
            let at = stack.floor + self.index as usize;
            stack.slots[at]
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
        owned_stack(run, |stack| {
            stack.slots[stack.floor + self.index as usize] = Some(slot)
        });
        result
    }

    /// A clone of the value.
    pub fn get(self, run: Run<'_, '_>) -> T {
        self.with(run, |value| value.clone())
    }
}
