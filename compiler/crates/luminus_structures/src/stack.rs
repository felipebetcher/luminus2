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
//! The room of the thread a walk begins on is read from the system, as
//! `stacker` reads it: the lowest address of the stack of the calling
//! thread, once for each thread (`bottom`). No caller says what room a
//! thread has, so none can say more than it has; a caller may say that a
//! walk takes less of it (`Stacks::room`), which only makes it cross
//! sooner. Where the system does not say, the thread is taken to have
//! none, and the first level of the walk crosses to a stack of its own.
//!
//! Here a new stack is the stack of a thread, which needs nothing but the
//! standard library: the thread that ran out hands the level over and
//! waits, so one thread runs at a time and the two never share anything.
//! Each stack is twice the one before, from `Stacks::first` up to `LARGEST`.
//! A stack is kept until its `GrowingStack` is dropped, parked while it
//! is not in use, so its pages are touched once and a walk that goes back
//! to a depth it left finds the stack there. Then a stack of at most
//! `KEPT` bytes is kept for the walks that follow on the thread the walk
//! was dropped on, one of each size, so a walk made for each of many runs
//! starts a thread once and not once a run; a walk that grows a larger
//! stack has walked more than starting it costs. The limit bounds the
//! stacks in use, never those kept: a stack kept is a memo of the thread
//! made, and whether a level may run depends on its depth alone, whatever
//! walks ran before under other limits.
//!
//! Time: one comparison for a level that has room. A level that crosses
//! to another stack costs a hand-over and a hand-back, each a wake of a
//! parked thread, or a few hundred nanoseconds where the other side is
//! still spinning (`SPINS`). A loop that stands just above the end of a
//! stack and nests below it at every turn pays that crossing at every
//! turn, which is the worst case; a thread is started once for each
//! stack, however often it is crossed to. Making a walk takes the stacks
//! kept on its thread, and reads the room of the thread once a thread.
//! Space: what the recursion uses, in stacks whose sizes sum to at most
//! the largest limit given, each reserved when first reached and released
//! when the owner is dropped, but those kept for the next walk.
//!
//! This is the one module of the workspace with `unsafe`. It asks the
//! system where the stack of a thread ends. It erases the
//! lifetime of the work handed over, and runs on another thread work
//! that is not `Send`. Both stand on one fact: `Grown::run` returns only
//! after the other thread has finished the work, and no two threads ever
//! run at the same time. So what the work borrows is alive while it
//! runs, and what it holds is never read from two threads at once. What
//! this does not cover is work that depends on which thread runs it: a
//! guard of a lock taken outside and released inside, or a value of a
//! thread-local read on both sides. A caller must hold none across
//! `deeper`, but the draw that numbers the stores (`numbering.rs`), which
//! a crossing carries to the stack it crosses to.

#![allow(unsafe_code)]

use std::any::Any;
use std::cell::{Cell, RefCell, UnsafeCell};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering};
use std::thread::{JoinHandle, Thread};

use crate::numbering::Draw;

/// What is kept free at the end of a stack: more than a level of any
/// walk uses between two calls of `deeper`.
const RED_ZONE: usize = 256 << 10;
/// The largest stack grown: those after it are of this size.
const LARGEST: usize = 1 << 30;
/// The largest stack kept for the walks that follow on its thread.
const KEPT: usize = 16 << 20;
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
    /// The most bytes a walk nests on the thread it begins on, below the
    /// place it is made, before it crosses to a stack of its own; where
    /// the thread has less room, what it has. It only makes a walk cross
    /// sooner.
    pub room: usize,
    /// The first stack grown. Each after it is twice the one before.
    pub first: usize,
}

impl Stacks {
    /// The smallest sizes a walk runs on: a level on the thread it began
    /// on, and a level beyond the red zone on the first stack it grows.
    pub const SMALLEST: Self = Self {
        room: 64 << 10,
        first: RED_ZONE + (64 << 10),
    };

    /// The stack of a thread to run a walk on these stacks on: as much
    /// as the first stack it grows, below what runs above the walk, which
    /// is given as much again, so the walk has its room there. A
    /// recursion with no guard overflows it as soon as it nests deeper
    /// than a stack grown.
    #[must_use]
    pub fn thread(self) -> usize {
        self.first.saturating_mul(2)
    }
}

impl Default for Stacks {
    /// All the room of the thread.
    fn default() -> Self {
        Self {
            room: usize::MAX,
            first: 8 << 20,
        }
    }
}

/// The stacks of one walk: that of the thread it began on, and those it
/// grew or took from those kept on that thread.
pub struct GrowingStack {
    /// The lowest address a level may begin at on the stack in use.
    floor: usize,
    /// The stacks in use above the thread's own, the first first: each
    /// its place in `segments`, and the floor of the stack under it.
    in_use: Vec<(usize, usize)>,
    /// The stacks held, in use or idle.
    segments: Vec<Segment>,
    /// The bytes the stacks in use may sum to.
    limit: usize,
    /// The bytes of the stacks in use.
    bytes_in_use: usize,
    /// The size of the first stack grown.
    first: usize,
}

std::thread_local! {
    /// The lowest address of the stack of this thread, once read
    /// (`bottom`).
    static BOTTOM: Cell<Option<Option<usize>>> = const { Cell::new(None) };
    /// The stacks the walks dropped on this thread kept, idle, one of
    /// each size, for the walks that follow.
    static KEPT_STACKS: RefCell<Vec<Segment>> = const { RefCell::new(Vec::new()) };
}

/// The lowest address of the stack of the calling thread, as the system
/// says; none where it does not, or where the thread is ending.
fn bottom() -> Option<usize> {
    BOTTOM
        .try_with(|bottom| {
            if let Some(known) = bottom.get() {
                return known;
            }
            let read = system_bottom();
            bottom.set(Some(read));
            read
        })
        .ok()
        .flatten()
}

/// The lowest address of the stack of the calling thread: its highest
/// address less its size.
#[cfg(target_vendor = "apple")]
fn system_bottom() -> Option<usize> {
    use std::ffi::c_void;
    // A `pthread_t` is a pointer on these targets, passed as the word it
    // is, as Linux's below.
    unsafe extern "C" {
        fn pthread_self() -> usize;
        fn pthread_get_stackaddr_np(thread: usize) -> *mut c_void;
        fn pthread_get_stacksize_np(thread: usize) -> usize;
    }
    // SAFETY: each call reads the stack of the calling thread, which is
    // alive while it runs.
    let (top, size) = unsafe {
        let thread = pthread_self();
        (
            pthread_get_stackaddr_np(thread) as usize,
            pthread_get_stacksize_np(thread),
        )
    };
    top.checked_sub(size)
}

/// The lowest address of the stack of the calling thread, from the
/// attributes of the running thread, as the standard library reads it
/// for the guard page of a thread.
#[cfg(any(target_os = "linux", target_os = "android"))]
fn system_bottom() -> Option<usize> {
    use std::ffi::{c_int, c_void};
    /// Room for a `pthread_attr_t`, which is at most 64 bytes on the
    /// targets of Linux.
    #[repr(C, align(16))]
    struct Attributes([u8; 128]);
    unsafe extern "C" {
        fn pthread_self() -> usize;
        fn pthread_getattr_np(thread: usize, attributes: *mut Attributes) -> c_int;
        fn pthread_attr_getstack(
            attributes: *const Attributes,
            address: *mut *mut c_void,
            size: *mut usize,
        ) -> c_int;
        fn pthread_attr_destroy(attributes: *mut Attributes) -> c_int;
    }
    let mut attributes = Attributes([0; 128]);
    let mut address: *mut c_void = std::ptr::null_mut();
    let mut size = 0;
    // SAFETY: the attributes are written by `pthread_getattr_np` before
    // they are read, and destroyed once read.
    unsafe {
        if pthread_getattr_np(pthread_self(), &raw mut attributes) != 0 {
            return None;
        }
        let read = pthread_attr_getstack(&raw const attributes, &raw mut address, &raw mut size);
        pthread_attr_destroy(&raw mut attributes);
        (read == 0).then_some(address as usize)
    }
}

/// Where the system says nothing of the stack of a thread.
#[cfg(not(any(target_vendor = "apple", target_os = "linux", target_os = "android")))]
fn system_bottom() -> Option<usize> {
    None
}

/// The lowest address a level may begin at on the stack of the calling
/// thread: the red zone above its end. Where the system does not say
/// where it ends, a thread this module made with `size` bytes is taken
/// to end `size` below the caller, and any other to have no room.
fn floor(size: Option<usize>) -> usize {
    match (bottom(), size) {
        (Some(bottom), _) => bottom.saturating_add(RED_ZONE),
        (None, Some(size)) => here().saturating_sub(size.saturating_sub(RED_ZONE)),
        (None, None) => usize::MAX,
    }
}

/// The lowest address code may run at on the stack of the calling
/// thread, the red zone kept free below it; `usize::MAX` where the system
/// does not say where the stack ends.
#[must_use]
pub fn native_floor() -> usize {
    floor(None)
}

/// Where the native stack of the caller is: the stack pointer, read from
/// its register.
#[inline(always)]
#[must_use]
pub fn here() -> usize {
    #[cfg(all(target_arch = "aarch64", not(miri)))]
    {
        let pointer: usize;
        // SAFETY: the instruction reads a register and touches nothing.
        unsafe {
            std::arch::asm!("mov {}, sp", out(reg) pointer, options(nomem, nostack, preserves_flags));
        }
        pointer
    }
    #[cfg(all(target_arch = "x86_64", not(miri)))]
    {
        let pointer: usize;
        // SAFETY: as above.
        unsafe {
            std::arch::asm!("mov {}, rsp", out(reg) pointer, options(nomem, nostack, preserves_flags));
        }
        pointer
    }
    // Elsewhere, and under Miri, which runs no assembly: the address of
    // a local, which is on the stack.
    #[cfg(any(miri, not(any(target_arch = "aarch64", target_arch = "x86_64"))))]
    {
        let marker = 0_u8;
        std::hint::black_box(&raw const marker) as usize
    }
}

impl GrowingStack {
    /// The stack of the thread this is called on, which may grow by
    /// `limit` bytes, from the stacks kept on the thread.
    #[must_use]
    pub fn new(limit: usize, stacks: Stacks) -> Self {
        let floor = floor(None).max(here().saturating_sub(stacks.room));
        Self {
            floor,
            in_use: Vec::new(),
            segments: KEPT_STACKS
                .try_with(|kept| std::mem::take(&mut *kept.borrow_mut()))
                .unwrap_or_default(),
            limit,
            bytes_in_use: 0,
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

    /// Takes the next stack into use: one held and idle of its size, or
    /// one started; none where the stacks in use would pass the limit.
    fn grow(&mut self) -> Option<Grown> {
        let size = match self.in_use.last() {
            None => self.first,
            Some(&(below, _)) => (self.segments[below].size * 2).min(LARGEST),
        };
        if self.bytes_in_use.checked_add(size)? > self.limit {
            return None;
        }
        let idle = (0..self.segments.len()).find(|&segment| {
            self.segments[segment].size == size
                && !self.in_use.iter().any(|&(used, _)| used == segment)
        });
        let segment = match idle {
            Some(segment) => segment,
            None => {
                self.segments.push(Segment::start(size)?);
                self.segments.len() - 1
            }
        };
        let shared = Arc::clone(&self.segments[segment].shared);
        let thread = self.segments[segment].thread.as_ref()?.thread().clone();
        self.bytes_in_use += size;
        self.in_use.push((segment, self.floor));
        // SAFETY: the thread wrote its floor before it first went idle,
        // and `Segment::start` waited for that.
        self.floor = unsafe { *shared.floor.get() };
        Some(Grown(shared, thread))
    }

    /// Goes back to the stack under the one in use.
    fn shrink(&mut self) {
        let (segment, floor) = self.in_use.pop().expect("a stack was grown");
        self.floor = floor;
        self.bytes_in_use -= self.segments[segment].size;
    }
}

impl Drop for GrowingStack {
    /// Keeps the stacks of at most `KEPT` bytes on this thread, one of
    /// each size, and ends the others.
    fn drop(&mut self) {
        let segments = std::mem::take(&mut self.segments);
        let _ = KEPT_STACKS.try_with(move |kept| {
            let mut kept = kept.borrow_mut();
            for segment in segments {
                if segment.size <= KEPT && !kept.iter().any(|other| other.size == segment.size) {
                    kept.push(segment);
                }
            }
        });
    }
}

impl Drop for Segment {
    fn drop(&mut self) {
        self.shared.state.store(CLOSED, Ordering::Release);
        if let Some(thread) = self.thread.take() {
            thread.thread().unpark();
            // A thread that is closed while idle ends without a panic.
            let _ = thread.join();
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
        *shared.floor.get() = floor(Some(size));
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
    let draw = Draw::of_this_thread();
    let (result, spent) = grown.run(|| {
        draw.run(|| {
            let before = thread_counts();
            let result = level(context);
            let after = thread_counts();
            (result, (after.0 - before.0, after.1 - before.1))
        })
    });
    CROSSED.with(|crossed| {
        let (instructions, cycles) = crossed.get();
        crossed.set((instructions + spent.0, cycles + spent.1));
    });
    stack(context).shrink();
    Some(result)
}
