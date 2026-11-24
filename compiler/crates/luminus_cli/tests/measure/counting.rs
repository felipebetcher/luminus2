//! The allocator of the test binary: the system's, reporting each
//! allocation and each free to `HEAP` (`luminus_cli::Heap`), so the net
//! `measure` writes what the program held. The other nets pay a relaxed
//! atomic operation or two for each allocation and read nothing.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};

use luminus_cli::Heap;

/// What the process holds of the heap.
pub static HEAP: Heap = Heap::new();

struct Counting;

#[global_allocator]
static COUNTING: Counting = Counting;

// SAFETY: each call is the system's; the count is read by no allocation.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: as the caller promised of `layout`.
        let found = unsafe { System.alloc(layout) };
        if !found.is_null() {
            HEAP.allocated(layout.size());
        }
        found
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: as the caller promised of `layout`.
        let found = unsafe { System.alloc_zeroed(layout) };
        if !found.is_null() {
            HEAP.allocated(layout.size());
        }
        found
    }

    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        // SAFETY: as the caller promised of `at` and `layout`.
        unsafe { System.dealloc(at, layout) };
        HEAP.freed(layout.size());
    }

    unsafe fn realloc(&self, at: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: as the caller promised of `at`, `layout` and `size`.
        let moved = unsafe { System.realloc(at, layout, size) };
        if !moved.is_null() {
            if size >= layout.size() {
                HEAP.allocated(size - layout.size());
            } else {
                HEAP.freed(layout.size() - size);
            }
        }
        moved
    }
}
