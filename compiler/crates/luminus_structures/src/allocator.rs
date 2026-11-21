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
//! A small allocation is one of `LINK` to `LARGEST` bytes aligned to at
//! most `QUANTUM`. Its size is its class, and the system is asked for a
//! block of exactly that size aligned to `QUANTUM`. Every other
//! allocation goes to the system as it is.
//!
//! Time: a small allocation or free is a few loads and stores when its
//! list serves it, and one call of the system allocator when it does not.
//! Space: at most `KEPT` bytes of free blocks held by each thread, beside
//! what the system holds, and a word for each class; what a thread keeps
//! goes back to the system when the thread ends.
//!
//! # Provenance
//!
//! A pointer has, beside its address, the right to reach some bytes: its
//! provenance. Two rules of Rust's aliasing model bound what an allocator
//! that hands a block out again may do.
//!
//! - While a `Box` is an argument of a function, the bytes it points to
//!   are its own (it is protected): until the function returns, no
//!   pointer that is not derived from it may write them or free them. A
//!   box is often freed inside such a function, as the standard library's
//!   `ThreadInit::init(self: Box<Self>)` frees its own. So every access to
//!   a block, here and by its next owner, goes through the pointer its
//!   last owner gave it back by, or one derived from it. A pointer to the
//!   whole block made apart from that one, kept beside the block or
//!   rebuilt from its exposed address, is foreign to the box, and Miri
//!   refuses it under Stacked and Tree Borrows alike.
//! - Under Stacked Borrows a pointer reaches only the bytes of the type it
//!   was made for: the one a `Box<T>` passes to `dealloc` reaches its
//!   `size_of::<T>()` bytes and no more. Since that is the pointer a
//!   block is reached through afterwards, a block is never given out for
//!   more bytes than an owner gave it back with, and the system frees it
//!   through that pointer too. So a block of the system is of the size of
//!   its class exactly, and a class is one size. Tree Borrows lets a
//!   pointer reach past its type, and would allow classes of several
//!   sizes; the code keeps to both models.
//!
//! # Safety
//!
//! What every step stands on is one invariant: a block on a list of class
//! `c` is a block the system allocator gave for the layout of class `c`
//! (`class_layout`), that no one else holds, whose first word is the link
//! to the next block of the list, and whose pointer has the right to the
//! whole block.
//!
//! - Every small allocation asks the system for the layout of its class,
//!   and frees with that layout. So any block of a class may serve any
//!   allocation of the class, whichever thread made it: a block freed on
//!   another thread than the one that took it is an ordinary block of its
//!   class there, and nothing is ever handed back to the thread that made
//!   it. Which thread frees a block to the system does not matter to the
//!   system allocator.
//! - The caller of `dealloc` gives up the block, and gives the layout it
//!   was allocated with (the contract of `GlobalAlloc`), so a pointer
//!   with the right to its `layout.size()` bytes: the class read from
//!   that layout is the class it was taken at, and the size of its block.
//!   A class is at least `LINK` bytes on a block aligned to `QUANTUM`, so
//!   a link fits at its start.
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
//!
//! # Under AddressSanitizer
//!
//! A block on a list is allocated still, for the system, so the
//! sanitizer would let it be read. Built with the sanitizer, a block is
//! poisoned while it is on a list, so that a read or a write of it is
//! reported as one of memory that was freed. Every small block is of the
//! size it was asked for, so the sanitizer's guard after it is where the
//! block ends.

#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::UnsafeCell;
use std::ptr::null_mut;

#[global_allocator]
static ALLOCATOR: Allocator = Allocator;

/// The alignment of every small block.
const QUANTUM: usize = 16;

/// The size of a link, the smallest small block.
const LINK: usize = size_of::<*mut Free>();

/// The size of the largest small block.
const LARGEST: usize = 1024;

/// The number of classes, one for each size from `LINK` to `LARGEST`.
const CLASSES: usize = LARGEST - LINK + 1;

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

#[cfg(sanitize = "address")]
unsafe extern "C" {
    fn __asan_poison_memory_region(address: *const u8, size: usize);
    fn __asan_unpoison_memory_region(address: *const u8, size: usize);
}

/// Has the sanitizer report every read or write of a block put on a
/// list.
#[cfg(sanitize = "address")]
fn poison(block: *mut Free, class: usize) {
    // SAFETY: a block of the system, of the size of its class.
    unsafe { __asan_poison_memory_region(block.cast(), class_layout(class).size()) };
}

/// Lets a block taken from a list be read and written again.
#[cfg(sanitize = "address")]
fn unpoison(block: *mut Free, class: usize) {
    // SAFETY: a block of the system, of the size of its class.
    unsafe { __asan_unpoison_memory_region(block.cast(), class_layout(class).size()) };
}

#[cfg(not(sanitize = "address"))]
fn poison(_: *mut Free, _: usize) {}

#[cfg(not(sanitize = "address"))]
fn unpoison(_: *mut Free, _: usize) {}

/// The class of a layout, if it is small.
fn class(layout: Layout) -> Option<usize> {
    if (LINK..=LARGEST).contains(&layout.size()) && layout.align() <= QUANTUM {
        Some(layout.size() - LINK)
    } else {
        None
    }
}

/// The layout every block of a class is allocated and freed with.
fn class_layout(class: usize) -> Layout {
    // SAFETY: the size is positive and far below `isize::MAX`, and the
    // alignment a power of two.
    unsafe { Layout::from_size_align_unchecked(class + LINK, QUANTUM) }
}

impl Drop for Cache {
    fn drop(&mut self) {
        for (class, list) in self.lists.iter_mut().enumerate() {
            let mut block = *list;
            while !block.is_null() {
                unpoison(block, class);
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
                unpoison(block, class);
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
            // SAFETY: a block of the size of the layout.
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
            // SAFETY: the caller gives the block up, through a pointer
            // with the right to the whole of it, and a link fits at its
            // start.
            unsafe {
                block.write(Free {
                    next: cache.lists[class],
                })
            };
            poison(block, class);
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
            // SAFETY: neither block is small, so both are the system's
            // as they are.
            (None, None) => unsafe { System.realloc(pointer, layout, new_size) },
            _ if new_size == layout.size() => pointer,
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
