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
    spread(items, threads, None, work)
}

/// As `in_parallel`, on threads that each have a stack of `stack` bytes,
/// for work that nests as deep as what it reads. The caller's thread only
/// waits, since its stack is what it is.
pub fn in_parallel_with_stack<Item: Sync, Output: Send>(
    items: &[Item],
    threads: usize,
    stack: usize,
    work: impl Fn(&Item) -> Output + Sync,
) -> Vec<Output> {
    spread(items, threads, Some(stack), work)
}

fn spread<Item: Sync, Output: Send>(
    items: &[Item],
    threads: usize,
    stack: Option<usize>,
    work: impl Fn(&Item) -> Output + Sync,
) -> Vec<Output> {
    let threads = threads.min(items.len());
    if stack.is_none() && threads <= 1 {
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
        let spawned = if stack.is_some() {
            threads
        } else {
            threads - 1
        };
        let workers: Vec<_> = (0..spawned)
            .map(|_| {
                let mut builder = std::thread::Builder::new();
                if let Some(stack) = stack {
                    builder = builder.stack_size(stack);
                }
                builder
                    .spawn_scoped(scope, take)
                    .expect("the system starts a thread")
            })
            .collect();
        let mut made = if stack.is_some() { Vec::new() } else { take() };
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
