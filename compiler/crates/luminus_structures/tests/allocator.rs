//! The global allocator (`allocator.rs`) under what the compiler does to
//! it: blocks of every small size and beyond, kept whole while held,
//! freed on another thread than the one that took them, grown and
//! shrunk, blocks given back through a pointer to part of them, and
//! threads that end with blocks kept.
//!
//! Under Miri, which runs it some thousand times slower, each test does
//! less of the same: fewer rounds, threads and sizes, still on both sides
//! of the smallest and the largest small size.

// The allocator is linked with the crate, which nothing here names.
use luminus_structures as _;
use std::sync::mpsc;

/// A block of `size` bytes, each byte saying the block and its place.
fn filled(size: usize, seed: usize) -> Vec<u8> {
    (0..size)
        .map(|at| (seed.wrapping_mul(31) ^ at) as u8)
        .collect()
}

fn whole(block: &[u8], seed: usize) -> bool {
    block
        .iter()
        .enumerate()
        .all(|(at, byte)| *byte == (seed.wrapping_mul(31) ^ at) as u8)
}

/// The largest size the allocator keeps.
const LARGEST_SMALL: usize = 1024;

/// `count`, or `under_miri` under Miri.
const fn scaled(count: usize, under_miri: usize) -> usize {
    if cfg!(miri) { under_miri } else { count }
}

/// Sizes across the small ones, around the smallest and the largest, and
/// beyond.
fn sizes() -> impl Iterator<Item = usize> {
    (1..=1100).step_by(scaled(7, 97)).chain([
        7,
        8,
        9,
        1023,
        1024,
        1025,
        4096,
        scaled(1 << 20, 1 << 11),
    ])
}

#[test]
fn blocks_freed_on_another_thread_stay_whole_and_are_taken_again() {
    let (send, receive) = mpsc::channel::<Vec<(usize, Vec<u8>)>>();
    let made = std::thread::spawn(move || {
        for round in 0..scaled(200, 3) {
            let blocks = sizes().map(|size| (round + size, filled(size, round + size)));
            send.send(blocks.collect())
                .expect("the other side is alive");
        }
    });
    let mut held = Vec::new();
    for blocks in receive {
        for (seed, block) in &blocks {
            assert!(whole(block, *seed));
        }
        // Half are freed here, on another thread than the one that took
        // them, and taken again by the blocks made below.
        held.extend(blocks.into_iter().step_by(2));
        let again: Vec<_> = sizes().map(|size| filled(size, size)).collect();
        for (block, size) in again.iter().zip(sizes()) {
            assert!(whole(block, size));
        }
        for (seed, block) in &held {
            assert!(whole(block, *seed));
        }
        if held.len() > 2_000 {
            held.drain(..1_000);
        }
    }
    made.join().expect("the thread that made the blocks ends");
}

#[test]
fn a_block_grown_or_shrunk_keeps_what_it_held() {
    for from in sizes() {
        for to in sizes() {
            let mut block = filled(from, from);
            block.resize(to, 0);
            let kept = from.min(to);
            assert!(whole(&block[..kept], from));
            assert!(block[kept..].iter().all(|byte| *byte == 0));
        }
    }
}

/// A block freed through a `Box` has, in the pointer it is freed by, the
/// right to the bytes of the box only, which may be fewer than the block.
#[test]
fn a_block_given_back_through_a_pointer_to_part_of_it_serves_whole() {
    for size in (1..=LARGEST_SMALL).step_by(scaled(1, 13)) {
        drop(filled(size, size).into_boxed_slice());
        // A block a little larger, as large as the one just freed may be.
        let edge = size.next_multiple_of(16);
        assert!(whole(&filled(edge, edge), edge));
        // A box of `size` bytes, grown.
        let mut grown = Vec::from(filled(size, size).into_boxed_slice());
        grown.resize(edge, 0);
        assert!(whole(&grown[..size], size));
    }
}

#[test]
fn threads_that_end_with_blocks_kept_hand_them_on() {
    for _ in 0..scaled(50, 1) {
        let threads: Vec<_> = (0..scaled(8, 3))
            .map(|thread| {
                std::thread::spawn(move || {
                    let blocks: Vec<_> = sizes().map(|size| filled(size, thread + size)).collect();
                    // Zeroed blocks, small ones taken again from those
                    // just freed, and one beyond the classes.
                    for words in [2, 20, 120, 300] {
                        drop(filled(words * 8, thread));
                        let zeroed = vec![0_u64; words];
                        assert!(zeroed.iter().all(|word| *word == 0));
                    }
                    blocks
                })
            })
            .collect();
        for (thread, handle) in threads.into_iter().enumerate() {
            let blocks = handle.join().expect("a thread ends");
            for (block, size) in blocks.iter().zip(sizes()) {
                assert!(whole(block, thread + size));
            }
        }
    }
}
