//! The bytes a process holds on the heap: those live now and the most
//! live at once, as the program asked for them. An allocator reports
//! each allocation and each free to a `Heap` (the test binary's,
//! `luminus_cli/tests/measure/counting.rs`), so the count follows the
//! program and not what the system's allocator keeps of what was freed,
//! which moves with the machine's memory pressure.
//!
//! An allocation costs a relaxed atomic addition and a load, and one more
//! atomic operation where it raises the most; a free costs a relaxed
//! subtraction. A stretch (`Heap::start`) costs two operations at each
//! end. On one thread every count is exact. On several the count of the
//! process stays exact, and a stretch counts what every thread held while
//! it was open.

use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::Relaxed;

/// The bytes live on the heap and the most live at once.
pub struct Heap {
    live: AtomicUsize,
    most: AtomicUsize,
}

impl Heap {
    pub const fn new() -> Self {
        Self {
            live: AtomicUsize::new(0),
            most: AtomicUsize::new(0),
        }
    }

    pub fn allocated(&self, bytes: usize) {
        let live = self.live.fetch_add(bytes, Relaxed) + bytes;
        if live > self.most.load(Relaxed) {
            self.most.fetch_max(live, Relaxed);
        }
    }

    pub fn freed(&self, bytes: usize) {
        self.live.fetch_sub(bytes, Relaxed);
    }

    /// The most bytes live at once since the process began.
    pub fn most(&self) -> usize {
        self.most.load(Relaxed)
    }

    /// Opens a stretch, which counts the most bytes live at once from
    /// here beyond those live here. The most of the process is kept
    /// aside meanwhile and given back when the stretch is dropped.
    pub fn start(&self) -> Stretch<'_> {
        let live = self.live.load(Relaxed);
        Stretch {
            heap: self,
            live,
            most: self.most.swap(live, Relaxed),
        }
    }
}

impl Default for Heap {
    fn default() -> Self {
        Self::new()
    }
}

/// A stretch of a process, opened by `Heap::start`.
pub struct Stretch<'heap> {
    heap: &'heap Heap,
    /// The bytes live where it opened.
    live: usize,
    /// The most of the process before it opened.
    most: usize,
}

impl Stretch<'_> {
    /// The most bytes live at once in the stretch beyond those live where
    /// it opened.
    pub fn end(self) -> usize {
        self.heap.most.load(Relaxed).saturating_sub(self.live)
    }
}

impl Drop for Stretch<'_> {
    fn drop(&mut self) {
        self.heap.most.fetch_max(self.most, Relaxed);
    }
}
