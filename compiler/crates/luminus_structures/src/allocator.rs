//! The global allocator of every program of the compiler: a cache of free
//! small blocks for each thread, over the system allocator.
//!
//! The system allocator of macOS slows threads of one process down when
//! they allocate and free at the same time, though no lock is waited on:
//! two threads checking blocks each ran a third to a half slower than one.
//! Here a small block that is freed goes on a list of its size kept by
//! the thread that frees it, and the next allocation of that size on that
//! thread takes it back, so the common path touches nothing another
//! thread writes. The system is asked only when a list is empty, and is
//! given a block back only when a thread already keeps `KEPT` bytes.
//!
//! A small allocation is one of at most `LARGEST` bytes aligned to at
//! most `QUANTUM`; its size is rounded up to a multiple of `QUANTUM`,
//! which is its class. Every other allocation goes to the system as it
//! is.
//!
//! Time: a small allocation or free is a few loads and stores when its
//! list serves it, and one call of the system allocator when it does not.
//! Space: at most `KEPT` bytes of free blocks held by each thread, beside
//! what the system holds; what a thread keeps goes back to the system
//! when the thread ends.
//!
//! # Safety
//!
//! What every step stands on is one invariant: a block on a list of class
//! `c` is a block the system allocator gave for the layout of class `c`
//! (`class_layout`), that no one else holds, and whose first word is the
//! link to the next block of the list.
//!
//! - Every small allocation asks the system for the layout of its class,
//!   never for its own size, and frees with that layout. So any block of
//!   a class may serve any allocation of the class, whichever thread
//!   made it: a block freed on another thread than the one that took it
//!   is an ordinary block of its class there, and nothing is ever handed
//!   back to the thread that made it. Which thread frees a block to the
//!   system does not matter to the system allocator.
//! - The caller of `dealloc` gives up the block, and gives the layout it
//!   was allocated with (the contract of `GlobalAlloc`); the class read
//!   from that layout is the class it was taken at. A class is at least
//!   `QUANTUM` bytes aligned to `QUANTUM`, so a link fits at its start.
//! - The lists of a thread are in its own thread-local `Cache`, reached
//!   through `UnsafeCell` by that thread only. No call made while a
//!   `Cache` is borrowed reaches this allocator again: the system
//!   allocator does not, and the standard library keeps its list of
//!   thread-local destructors in the system allocator for this reason.
//!   So the borrows never overlap.
//! - When a thread ends, its `Cache` gives every block back to the
//!   system. Code that runs after that, in later destructors of the
//!   thread, finds no cache (`try_with` fails) and goes to the system
//!   directly, through the same layouts.

#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::ptr::null_mut;

#[global_allocator]
static ALLOCATOR: Allocator = Allocator;

/// The step between two classes, and the alignment of every class.
const QUANTUM: usize = 16;

/// The number of classes of small blocks.
const CLASSES: usize = 64;

/// The size of the largest small block.
const LARGEST: usize = QUANTUM * CLASSES;

/// The bytes of free blocks a thread keeps; a block freed beyond them
/// goes back to the system.
const KEPT: usize = 1 << 20;

/// The global allocator.
struct Allocator;

/// A free block: its first word links to the next on its list.
struct Free {
    next: *mut Free,
}

/// The free blocks a thread keeps, a list for each class.
struct Cache {
    lists: [*mut Free; CLASSES],
    /// The bytes of the blocks on the lists.
    kept: usize,
}

thread_local! {
    static CACHE: UnsafeCell<Cache> = const {
        UnsafeCell::new(Cache { lists: [null_mut(); CLASSES], kept: 0 })
    };
}

/// The class of a layout, if it is small.
fn class(layout: Layout) -> Option<usize> {
    if layout.size() <= LARGEST && layout.align() <= QUANTUM {
        Some(layout.size().div_ceil(QUANTUM).max(1) - 1)
    } else {
        None
    }
}

/// The layout every block of a class is allocated and freed with.
fn class_layout(class: usize) -> Layout {
    // SAFETY: the size is a positive multiple of the alignment, a power
    // of two, and far below `isize::MAX`.
    unsafe { Layout::from_size_align_unchecked((class + 1) * QUANTUM, QUANTUM) }
}

impl Drop for Cache {
    fn drop(&mut self) {
        for (class, list) in self.lists.iter_mut().enumerate() {
            let mut block = *list;
            while !block.is_null() {
                // SAFETY: by the invariant, a block of the list is the
                // system's, of the layout of its class, held by no one,
                // with its link at its start.
                unsafe {
                    let next = (*block).next;
                    System.dealloc(block.cast(), class_layout(class));
                    block = next;
                }
            }
            *list = null_mut();
        }
        self.kept = 0;
    }
}

// SAFETY: see the module.
unsafe impl GlobalAlloc for Allocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let Some(class) = class(layout) else {
            // SAFETY: the caller's layout, passed on.
            return unsafe { System.alloc(layout) };
        };
        let taken = CACHE.try_with(|cache| {
            // SAFETY: only this thread reaches its cache, and nothing
            // below calls back into the allocator.
            let cache = unsafe { &mut *cache.get() };
            let block = cache.lists[class];
            if !block.is_null() {
                // SAFETY: a block of the list, so its link is readable.
                cache.lists[class] = unsafe { (*block).next };
                cache.kept -= class_layout(class).size();
            }
            block
        });
        match taken {
            Ok(block) if !block.is_null() => block.cast(),
            // SAFETY: the layout of a class is not of size zero.
            _ => unsafe { System.alloc(class_layout(class)) },
        }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if class(layout).is_none() {
            // SAFETY: the caller's layout, passed on.
            return unsafe { System.alloc_zeroed(layout) };
        }
        // SAFETY: the caller's layout.
        let block = unsafe { self.alloc(layout) };
        if !block.is_null() {
            // SAFETY: a block of at least the size of the layout.
            unsafe { block.write_bytes(0, layout.size()) };
        }
        block
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        let Some(class) = class(layout) else {
            // SAFETY: the caller's block and layout, passed on.
            return unsafe { System.dealloc(pointer, layout) };
        };
        let size = class_layout(class).size();
        let kept = CACHE.try_with(|cache| {
            // SAFETY: only this thread reaches its cache, and nothing
            // below calls back into the allocator.
            let cache = unsafe { &mut *cache.get() };
            if cache.kept + size > KEPT {
                return false;
            }
            let block = pointer.cast::<Free>();
            // SAFETY: the caller gives the block up; it is of its class,
            // so a link fits at its start.
            unsafe {
                block.write(Free {
                    next: cache.lists[class],
                })
            };
            cache.lists[class] = block;
            cache.kept += size;
            true
        });
        if !matches!(kept, Ok(true)) {
            // SAFETY: the block was taken with the layout of its class.
            unsafe { System.dealloc(pointer, class_layout(class)) };
        }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the alignment is the old one, and the caller keeps the
        // size within `isize::MAX` once rounded.
        let new_layout = unsafe { Layout::from_size_align_unchecked(new_size, layout.align()) };
        match (class(layout), class(new_layout)) {
            (Some(old), Some(new)) if old == new => pointer,
            // SAFETY: neither block is small, so both are the system's
            // as they are.
            (None, None) => unsafe { System.realloc(pointer, layout, new_size) },
            _ => {
                // SAFETY: the new layout is not of size zero.
                let moved = unsafe { self.alloc(new_layout) };
                if !moved.is_null() {
                    // SAFETY: two distinct blocks, each at least as large
                    // as what is copied; the old one is then given up.
                    unsafe {
                        moved.copy_from_nonoverlapping(pointer, layout.size().min(new_size));
                        self.dealloc(pointer, layout);
                    }
                }
                moved
            }
        }
    }
}
