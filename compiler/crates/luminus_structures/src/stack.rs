//! A stack that grows: a recursion as deep as memory allows.
//!
//! A walk of a tree nests once for each level of the tree, and the stack
//! of a thread is a fixed reservation. `deeper` is called at each level.
//! It runs the level in place while the stack in use has room, and on a
//! new stack otherwise, so the depth of a walk is bounded by the bytes
//! its owner allows and by nothing else. rustc does the same at each of
//! its recursions (`ensure_sufficient_stack`, over the `stacker` crate,
//! whose `maybe_grow` makes the same test and switches the stack pointer
//! in assembly for each target).
//!
//! Here a new stack is the stack of a thread, which needs nothing but the
//! standard library: the thread that ran out hands the level over and
//! waits, so one thread runs at a time and the two never share anything.
//! Each stack is twice the one before, from `Stacks::first` up to `LARGEST`. A
//! thread is kept until its `GrowingStack` is dropped, parked while its
//! stack is not in use, so its pages are touched once and a walk that
//! goes back to a depth it left finds the stack there. The limit bounds
//! the stacks in use, never those kept: a stack kept is a memo of the
//! thread made, and whether a level may run depends on its depth alone,
//! whatever walks ran before under other limits.
//!
//! Time: one comparison for a level that has room. A level that crosses
//! to another stack costs a hand-over and a hand-back, each a wake of a
//! parked thread, or a few hundred nanoseconds where the other side is
//! still spinning (`SPINS`). A loop that stands just above the end of a
//! stack and nests below it at every turn pays that crossing at every
//! turn, which is the worst case; a thread is started once for each
//! stack, however often it is crossed to. Space: what the recursion
//! uses, in stacks whose sizes sum to at most the largest limit given,
//! each reserved when first reached and released when the owner is
//! dropped.
//!
//! This is the one module of the workspace with `unsafe`. It erases the
//! lifetime of the work handed over, and runs on another thread work
//! that is not `Send`. Both stand on one fact: `Grown::run` returns only
//! after the other thread has finished the work, and no two threads ever
//! run at the same time. So what the work borrows is alive while it
//! runs, and what it holds is never read from two threads at once. What
//! this does not cover is work that depends on which thread runs it: a
//! guard of a lock taken outside and released inside, or a value of a
//! thread-local read on both sides. A caller must hold none across
//! `deeper`.

#![allow(unsafe_code)]

use std::any::Any;
use std::cell::UnsafeCell;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering};
use std::thread::{JoinHandle, Thread};

/// What is kept free at the end of a stack: more than a level of any
/// walk uses between two calls of `deeper`.
const RED_ZONE: usize = 256 << 10;
/// The largest stack grown: those after it are of this size.
const LARGEST: usize = 1 << 30;
/// How many times a side looks for the other's answer before it parks.
const SPINS: u32 = 1 << 10;

const IDLE: u8 = 0;
const POSTED: u8 = 1;
const DONE: u8 = 2;
const CLOSED: u8 = 3;

type Job = *mut (dyn FnMut() + 'static);
type Panic = Box<dyn Any + Send + 'static>;

/// What the two threads of a stack pass each other. `state` says whose
/// turn it is, and each cell is touched only by the side whose turn it
/// is: the owner while `IDLE` or `DONE`, the stack's thread while
/// `POSTED`.
struct Shared {
    state: AtomicU8,
    job: UnsafeCell<Option<Job>>,
    panic: UnsafeCell<Option<Panic>>,
    waiter: UnsafeCell<Option<Thread>>,
    /// The lowest address a level may begin at on this stack.
    floor: UnsafeCell<usize>,
}

// SAFETY: the cells are read and written by one side at a time, as
// `state` says, and each change of `state` is a synchronization.
unsafe impl Send for Shared {}
// SAFETY: as above.
unsafe impl Sync for Shared {}

struct Segment {
    shared: Arc<Shared>,
    thread: Option<JoinHandle<()>>,
    size: usize,
}

/// The sizes a `GrowingStack` starts from. They change no answer: a
/// walk on small stacks crosses to another more often, and reaches the
/// same depth within the same limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stacks {
    /// What the thread a `GrowingStack` is made on is taken to have below
    /// the place where it is made, the red zone included.
    pub room: usize,
    /// The first stack grown. Each after it is twice the one before.
    pub first: usize,
}

impl Stacks {
    /// The smallest sizes a walk runs on: a level beyond the red zone on
    /// the thread it began on, and on the first stack it grows.
    pub const SMALLEST: Self = Self {
        room: RED_ZONE + (64 << 10),
        first: RED_ZONE + (64 << 10),
    };
}

impl Default for Stacks {
    /// The standard library gives a thread two megabytes; half of it is
    /// taken to be below the caller.
    fn default() -> Self {
        Self {
            room: 1 << 20,
            first: 8 << 20,
        }
    }
}

/// The stacks of one walk: that of the thread it began on, and those it
/// grew.
pub struct GrowingStack {
    /// The lowest address a level may begin at on the stack in use.
    floor: usize,
    /// The floors of the stacks under the one in use, the first first.
    floors: Vec<usize>,
    /// The stacks grown so far, of which `floors.len()` are in use.
    segments: Vec<Segment>,
    /// The bytes the stacks in use may sum to.
    limit: usize,
    /// The bytes of the stacks in use.
    in_use: usize,
    /// The size of the first stack grown.
    first: usize,
}

/// The address of a local of the caller, which is where its stack is.
#[inline(always)]
fn here() -> usize {
    let marker = 0_u8;
    std::hint::black_box(&raw const marker) as usize
}

impl GrowingStack {
    /// The stack of the thread this is called on, which may grow by
    /// `limit` bytes. The thread has at least `stacks.room` below the
    /// caller.
    #[must_use]
    pub fn new(limit: usize, stacks: Stacks) -> Self {
        Self {
            floor: here().saturating_sub(stacks.room.saturating_sub(RED_ZONE)),
            floors: Vec::new(),
            segments: Vec::new(),
            limit,
            in_use: 0,
            first: stacks.first.max(RED_ZONE),
        }
    }

    /// From here on, the stacks in use may sum to `limit` bytes. The
    /// stacks grown before are kept, and count only while in use.
    pub fn limit(&mut self, limit: usize) {
        self.limit = limit;
    }

    /// Whether the stack in use is near its end.
    #[inline]
    fn is_low(&self) -> bool {
        here() < self.floor
    }

    /// Takes the next stack into use; none where the stacks in use
    /// would pass the limit.
    fn grow(&mut self) -> Option<Grown> {
        let level = self.floors.len();
        let size = match level.checked_sub(1) {
            None => self.first,
            Some(below) => (self.segments[below].size * 2).min(LARGEST),
        };
        if self.in_use.checked_add(size)? > self.limit {
            return None;
        }
        if level == self.segments.len() {
            self.segments.push(Segment::start(size)?);
        }
        self.in_use += size;
        let shared = Arc::clone(&self.segments[level].shared);
        self.floors.push(self.floor);
        // SAFETY: the thread wrote its floor before it first went idle,
        // and `Segment::start` waited for that.
        self.floor = unsafe { *shared.floor.get() };
        let thread = self.segments[level].thread.as_ref()?.thread().clone();
        Some(Grown(shared, thread))
    }

    /// Goes back to the stack under the one in use.
    fn shrink(&mut self) {
        self.floor = self.floors.pop().expect("a stack was grown");
        self.in_use -= self.segments[self.floors.len()].size;
    }
}

impl Drop for GrowingStack {
    fn drop(&mut self) {
        for segment in &mut self.segments {
            segment.shared.state.store(CLOSED, Ordering::Release);
            if let Some(thread) = segment.thread.take() {
                thread.thread().unpark();
                // A thread that is closed while idle ends without a panic.
                let _ = thread.join();
            }
        }
    }
}

impl Segment {
    fn start(size: usize) -> Option<Self> {
        let shared = Arc::new(Shared {
            state: AtomicU8::new(DONE),
            job: UnsafeCell::new(None),
            panic: UnsafeCell::new(None),
            waiter: UnsafeCell::new(Some(std::thread::current())),
            floor: UnsafeCell::new(0),
        });
        let theirs = Arc::clone(&shared);
        let thread = std::thread::Builder::new()
            .stack_size(size)
            .spawn(move || serve(&theirs, size))
            .ok()?;
        // The thread says its floor and goes idle.
        wait(&shared.state, |state| state == IDLE);
        Some(Self {
            shared,
            thread: Some(thread),
            size,
        })
    }
}

/// Waits until the state is one that `ready` accepts: looks a few times,
/// then parks between looks. Whoever changes the state unparks.
fn wait(state: &AtomicU8, ready: impl Fn(u8) -> bool) -> u8 {
    let mut spins = 0;
    loop {
        let now = state.load(Ordering::Acquire);
        if ready(now) {
            return now;
        }
        if spins < SPINS {
            spins += 1;
            std::hint::spin_loop();
        } else {
            std::thread::park();
        }
    }
}

/// The life of the thread of a stack: it runs each piece of work it is
/// handed, and ends when it is closed.
fn serve(shared: &Shared, size: usize) {
    // SAFETY: the state is `DONE`, as it was made, so the cells are this
    // side's until it says `IDLE`.
    let owner = unsafe {
        *shared.floor.get() = here().saturating_sub(size - RED_ZONE);
        (*shared.waiter.get()).take()
    };
    shared.state.store(IDLE, Ordering::Release);
    if let Some(owner) = owner {
        owner.unpark();
    }
    loop {
        if wait(&shared.state, |state| state == POSTED || state == CLOSED) == CLOSED {
            return;
        }
        // SAFETY: the state is `POSTED`, so the cells are this side's,
        // and the owner waits inside `Grown::run`, where what the job
        // borrows is alive.
        let waiter = unsafe {
            let job = (*shared.job.get()).take().expect("a job was posted");
            let outcome = catch_unwind(AssertUnwindSafe(|| (*job)()));
            *shared.panic.get() = outcome.err();
            (*shared.waiter.get()).take()
        };
        shared.state.store(DONE, Ordering::Release);
        if let Some(waiter) = waiter {
            waiter.unpark();
        }
    }
}

/// A stack taken into use, for one piece of work.
struct Grown(Arc<Shared>, Thread);

impl Grown {
    /// Runs the work on the stack and gives what it gives. A panic of
    /// the work goes on in the caller.
    fn run<T>(self, work: impl FnOnce() -> T) -> T {
        let shared = &*self.0;
        let mut work = Some(work);
        let mut result = None;
        let mut call = || {
            let work = work.take().expect("the work runs once");
            result = Some(work());
        };
        let job: *mut (dyn FnMut() + '_) = &raw mut call;
        // SAFETY: only the lifetime changes. The job is called before
        // this function returns and never after, since the function
        // waits for `DONE`.
        let job: Job = unsafe { std::mem::transmute(job) };
        assert_eq!(
            shared.state.load(Ordering::Acquire),
            IDLE,
            "a stack runs one piece of work at a time"
        );
        // SAFETY: the state is `IDLE`, so the cells are this side's.
        unsafe {
            *shared.job.get() = Some(job);
            *shared.waiter.get() = Some(std::thread::current());
        }
        shared.state.store(POSTED, Ordering::Release);
        self.1.unpark();
        wait(&shared.state, |state| state == DONE);
        // SAFETY: the state is `DONE`, so the cells are this side's.
        let panic = unsafe { (*shared.panic.get()).take() };
        shared.state.store(IDLE, Ordering::Release);
        if let Some(panic) = panic {
            resume_unwind(panic);
        }
        result.expect("the work ran")
    }
}

/// Runs one level of a recursion: in place while the stack in use has
/// room, on the next stack otherwise. `stack` finds the stacks of the
/// walk in its context. None where the stacks may grow no more, and the
/// level is then not run.
#[inline]
pub fn deeper<Context, T>(
    context: &mut Context,
    stack: impl Fn(&mut Context) -> &mut GrowingStack,
    level: impl FnOnce(&mut Context) -> T,
) -> Option<T> {
    if !stack(context).is_low() {
        return Some(level(context));
    }
    cross(context, stack, level)
}

std::thread_local! {
    /// The instructions and cycles levels this thread handed to a stack
    /// grown retired there.
    static CROSSED: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

/// The instructions and cycles this thread has retired, as the processor
/// counts them, with those of the levels it handed to a stack grown: the
/// checker's measure. macOS gives a thread's own by the call
/// `thread_selfcounts` (number 186, kind 1 for the pair); elsewhere, and
/// where the call fails, they are zero.
#[must_use]
pub fn thread_counts() -> (u64, u64) {
    let own = own_counts();
    let crossed = CROSSED.with(std::cell::Cell::get);
    (own.0 + crossed.0, own.1 + crossed.1)
}

#[cfg(target_os = "macos")]
fn own_counts() -> (u64, u64) {
    unsafe extern "C" {
        fn syscall(number: i32, ...) -> i32;
    }
    let mut counts = [0_u64; 2];
    // SAFETY: the call writes at most the 16 bytes it is given.
    let failed = unsafe { syscall(186, 1_i32, counts.as_mut_ptr(), 16_usize) };
    if failed != 0 {
        return (0, 0);
    }
    (counts[0], counts[1])
}

#[cfg(not(target_os = "macos"))]
fn own_counts() -> (u64, u64) {
    (0, 0)
}

/// How many times a level crossed to another stack, over the process:
/// read by the checker's measure.
pub static CROSSINGS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

#[inline(never)]
fn cross<Context, T>(
    context: &mut Context,
    stack: impl Fn(&mut Context) -> &mut GrowingStack,
    level: impl FnOnce(&mut Context) -> T,
) -> Option<T> {
    let grown = stack(context).grow()?;
    CROSSINGS.fetch_add(1, Ordering::Relaxed);
    let probe = crate::probe::taken();
    let (result, spent, probe) = grown.run(|| {
        crate::probe::put(probe);
        let before = thread_counts();
        let result = level(context);
        let after = thread_counts();
        (
            result,
            (after.0 - before.0, after.1 - before.1),
            crate::probe::taken(),
        )
    });
    crate::probe::put(probe);
    CROSSED.with(|crossed| {
        let (instructions, cycles) = crossed.get();
        crossed.set((instructions + spent.0, cycles + spent.1));
    });
    stack(context).shrink();
    Some(result)
}
