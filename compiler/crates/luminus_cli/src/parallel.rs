//! The same work over many things, on several threads.
//!
//! The threads take the things one at a time from a shared counter, so a
//! thread that ends a short one takes the next and none waits on a slow
//! one. The results come back in the order of the things, whatever the
//! order they were made in. O(the work) over the threads, and one result
//! held for each thing.

use std::sync::atomic::{AtomicUsize, Ordering};

/// The threads this machine runs at once.
#[must_use]
pub fn available_threads() -> usize {
    std::thread::available_parallelism().map_or(1, usize::from)
}

/// The result of `work` on each of `items`, in their order, made on up to
/// `threads` threads, the caller's among them. A panic of `work` is a
/// panic of the caller.
pub fn in_parallel<Item: Sync, Output: Send>(
    items: &[Item],
    threads: usize,
    work: impl Fn(&Item) -> Output + Sync,
) -> Vec<Output> {
    let threads = threads.min(items.len());
    if threads <= 1 {
        return items.iter().map(work).collect();
    }
    let next = AtomicUsize::new(0);
    let take = || {
        let mut made = Vec::new();
        loop {
            let index = next.fetch_add(1, Ordering::Relaxed);
            let Some(item) = items.get(index) else {
                return made;
            };
            made.push((index, work(item)));
        }
    };
    let mut outputs: Vec<Option<Output>> = items.iter().map(|_| None).collect();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (1..threads).map(|_| scope.spawn(take)).collect();
        let mut made = take();
        for worker in workers {
            match worker.join() {
                Ok(more) => made.extend(more),
                Err(panic) => std::panic::resume_unwind(panic),
            }
        }
        for (index, output) in made {
            outputs[index] = Some(output);
        }
    });
    outputs
        .into_iter()
        .map(|output| output.expect("every thing was taken once"))
        .collect()
}
