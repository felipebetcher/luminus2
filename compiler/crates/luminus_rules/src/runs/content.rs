//! What a run reads that never changes while it runs: what the maker of a
//! hole said, and a set of the world in the order by structure, which the
//! engine sorts since it alone orders holes. The driver lends a reader of
//! it for the time it drives (`reading`), and a run reads it as a call,
//! where it is awaited: it waits on nothing, so it pauses no run and takes
//! no step of the engine.
//!
//! A run that reads it where its driver lends no reader, as the words of
//! a fault are written with no rule around them, is ended there
//! (`Driven::Unlent`), whatever its frames do.
//!
//! Time: a read, the reader's; lending one, O(1).

use std::cell::Cell;
use std::marker::PhantomData;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;
use std::ptr::NonNull;

use luminus_structures::{Array, Contents, Kept};

use super::{Mark, Pushed, Run, Start, Stopped, Waitable, Waiting, resume_frame, thread};
use crate::datum::{Datum, Erased, Hole, ValueId};

/// What a run reads that never changes, as its driver lends it: the
/// engine, which alone holds what makers said and orders holes.
pub trait Content {
    /// What the maker of `hole` said.
    fn description(&self, hole: Hole) -> Erased;
    /// The items of the set `order` names, sorted by the order by
    /// structure with the engine's order of holes, kept as an array in the
    /// world's `Kept`: its word (`engine::in_order`).
    fn in_order(&self, order: InOrder) -> u64;
}

/// The reader a driver lends the runs on a thread, where it lends one.
pub(super) type Lent = Cell<Option<NonNull<dyn Content + 'static>>>;

/// `within`, with `content` lent to every run it drives on this thread:
/// a read of content is answered there, as a call. The reader lent before
/// is lent again where `within` returns, even by a panic.
pub fn reading<T>(content: &dyn Content, within: impl FnOnce() -> T) -> T {
    let thread = thread();
    // SAFETY: the reader is read only while `within` runs, which it
    // outlives: `Restored` lends the one before again where it returns.
    let lent = unsafe {
        std::mem::transmute::<NonNull<dyn Content + '_>, NonNull<dyn Content + 'static>>(
            NonNull::from(content),
        )
    };
    // SAFETY: the thread's state lives as long as the thread.
    let place = &unsafe { thread.as_ref() }.content;
    let _restored = Restored {
        place,
        before: place.replace(Some(lent)),
    };
    within()
}

/// The reader lent before, lent again where it drops.
struct Restored<'a> {
    place: &'a Lent,
    before: Option<NonNull<dyn Content + 'static>>,
}

impl Drop for Restored<'_> {
    fn drop(&mut self) {
        self.place.set(self.before);
    }
}

/// `read` of the reader lent to the run, or none where none is lent.
fn lent<R>(run: Run<'_, '_>, read: impl FnOnce(&dyn Content) -> R) -> Option<R> {
    // SAFETY: the thread's state lives as long as the thread.
    let lent = unsafe { run.thread.as_ref() }.content.get()?;
    // SAFETY: a reader is lent only while `reading` runs, whose borrow of
    // it outlives every run it drives (`reading`).
    Some(read(unsafe { lent.as_ref() }))
}

/// The run stopped where it read content its driver lent no reader of:
/// a frame that waits for the driver, which ends the run.
fn unlent<'run, T>(run: Run<'run, '_>, mark: Mark) -> Start<T> {
    // SAFETY: no other borrow of the stacks is alive (`stacks`).
    let stacks = unsafe { &mut *run.stacks().as_ptr() };
    stacks.stopped = Some(Stopped::Unlent);
    let at = stacks.reserve::<NeverRead<T>>();
    // SAFETY: `reserve` made the frame for this type.
    let serial = unsafe {
        stacks.seal(
            at,
            mark,
            resume_frame::<'static, 'static, NeverRead<T>>,
            NeverRead::<T>(PhantomData),
        )
    };
    Start::Waits(Waiting {
        serial,
        of: PhantomData,
    })
}

/// The frame of a read of content no reader was lent for: the run is
/// stopped, and its driver resumes none of its frames.
struct NeverRead<T>(PhantomData<fn() -> T>);

impl<T> Clone for NeverRead<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for NeverRead<T> {}

impl<'run, 'frame, T> Coroutine<Run<'run, 'frame>> for NeverRead<T> {
    type Yield = Pushed;
    type Return = T;

    fn resume(self: Pin<&mut Self>, _: Run<'run, 'frame>) -> CoroutineState<Pushed, T> {
        unreachable!("a run stopped is resumed no more")
    }
}

/// What the maker of a hole said, read as `D` (`requests::description`).
pub struct ReadDescription<D> {
    hole: Hole,
    of: PhantomData<fn() -> D>,
}

impl<D> ReadDescription<D> {
    pub(crate) fn new(hole: Hole) -> Self {
        ReadDescription {
            hole,
            of: PhantomData,
        }
    }
}

impl<D> Clone for ReadDescription<D> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<D> Copy for ReadDescription<D> {}

impl<'run, D: Datum> Waitable<'run> for ReadDescription<D> {
    type Output = D;

    #[inline]
    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<D> {
        match lent(run, |content| content.description(self.hole)) {
            Some(said) => Start::Done(said.read().unwrap_or_else(|| {
                panic!(
                    "a description read as `{}`, which it is not",
                    std::any::type_name::<D>()
                )
            })),
            None => unlent(run, mark),
        }
    }
}

/// A set of the world handed to the engine to be read in the order by
/// structure (`in_order`): its datum, and the function that reads it of
/// its kind, which only the request writes.
#[derive(Clone, Copy)]
pub struct InOrder {
    pub(crate) set: ValueId,
    pub(crate) put: fn(&Kept, ValueId, &Contents<'_>) -> u64,
}

impl std::fmt::Debug for InOrder {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("InOrder")
    }
}

/// The items of a set of the world in the order by structure, as an
/// array (`requests::in_order`).
pub struct ReadInOrder<T> {
    order: InOrder,
    of: PhantomData<fn() -> T>,
}

impl<T> ReadInOrder<T> {
    pub(crate) fn new(order: InOrder) -> Self {
        ReadInOrder {
            order,
            of: PhantomData,
        }
    }
}

impl<T> Clone for ReadInOrder<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for ReadInOrder<T> {}

impl<'run, T: Copy + 'static> Waitable<'run> for ReadInOrder<T> {
    type Output = Array<T>;

    #[inline]
    #[expect(
        clippy::disallowed_methods,
        reason = "the crossing of an array from the engine"
    )]
    fn start_at(self, run: Run<'run, '_>, mark: Mark) -> Start<Array<T>> {
        match lent(run, |content| content.in_order(self.order)) {
            Some(word) => Start::Done(Array::from_word(word)),
            None => unlent(run, mark),
        }
    }
}
