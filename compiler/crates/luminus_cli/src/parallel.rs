//! The same work over many things, on several threads.
//!
//! `in_parallel`: the threads take the things one at a time from a
//! shared counter, so a thread that ends a short one takes the next and
//! none waits on a slow one. The results come back in the order of the
//! things, whatever the order they were made in. O(the work) over the
//! threads, and one result held for each thing.
//!
//! `in_order`: the same where a thing waits on others, a queue of the
//! things whose waits are over.

use std::any::Any;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};
use std::thread::Scope;

/// The threads this machine runs at once.
#[must_use]
pub fn available_threads() -> usize {
    if let Some(threads) = std::env::var("LUMINUS_THREADS")
        .ok()
        .and_then(|threads| threads.parse().ok())
    {
        return threads;
    }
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

/// What the threads of `in_order` share, under one lock.
struct Queue<Shared> {
    shared: Shared,
    /// The things whose waits are over, each with its rank.
    ready: BinaryHeap<(u32, Reverse<usize>)>,
    /// For each thing, how many it still waits on.
    waiting: Vec<usize>,
    /// The things not done.
    left: usize,
    /// The threads waiting for a thing, those of them woken and not yet
    /// running, and the threads started.
    idle: usize,
    waking: usize,
    started: usize,
    /// The panic of a piece of work, which ends the run.
    panic: Option<Box<dyn Any + Send>>,
}

/// Does each thing after the things it waits on, on up to `threads`
/// threads, the caller's among them, and gives back what they share.
///
/// A thing is ready when every thing it waits on is done, and the ready
/// thing of the greatest `rank` is taken first: the caller ranks by the
/// longest chain of things that wait on it, so the critical path goes
/// first (cargo's `DependencyQueue`). `take` reads what is shared when a
/// thing is taken, `work` runs with no lock held, and `done` gives its
/// result to what is shared. A thread is started when a thing is ready
/// and no thread waits for one, so a chain of things starts none, and
/// threads are started once a run, never once a thing. A panic of `work`
/// wakes every thread and is the panic of the caller.
///
/// `waits_on` lists, for each thing, the things it waits on, each once,
/// and has no cycle. Time: O(the things and their waits) besides the
/// work, and O(log of the ready things) for each. Space: O(the things).
pub fn in_order<Shared: Send, Taken, Done>(
    waits_on: &[Vec<usize>],
    rank: &[u32],
    threads: usize,
    shared: Shared,
    take: impl Fn(usize, &Shared) -> Taken + Sync,
    work: impl Fn(Taken) -> Done + Sync,
    done: impl Fn(usize, Done, &mut Shared) + Sync,
) -> Shared {
    let count = waits_on.len();
    let mut waited_by = vec![Vec::new(); count];
    let mut waiting = vec![0; count];
    let mut ready = BinaryHeap::new();
    for (thing, waits) in waits_on.iter().enumerate() {
        waiting[thing] = waits.len();
        for other in waits {
            waited_by[*other].push(thing);
        }
        if waits.is_empty() {
            ready.push((rank[thing], Reverse(thing)));
        }
    }
    let queue = Mutex::new(Queue {
        shared,
        ready,
        waiting,
        left: count,
        idle: 0,
        waking: 0,
        started: 1,
        panic: None,
    });
    let wake = Condvar::new();
    let order = Order {
        queue: &queue,
        wake: &wake,
        waited_by: &waited_by,
        rank,
        threads: threads.max(1),
        take: &take,
        work: &work,
        done: &done,
    };
    std::thread::scope(|scope| order.serve(scope));
    let queue = queue.into_inner().expect("no lock is held across a panic");
    if let Some(panic) = queue.panic {
        std::panic::resume_unwind(panic);
    }
    queue.shared
}

/// What each thread of `in_order` reads.
struct Order<'run, Shared, Take, Work, Finish> {
    queue: &'run Mutex<Queue<Shared>>,
    wake: &'run Condvar,
    waited_by: &'run [Vec<usize>],
    rank: &'run [u32],
    threads: usize,
    take: &'run Take,
    work: &'run Work,
    done: &'run Finish,
}

impl<Shared, Take, Work, Finish> Clone for Order<'_, Shared, Take, Work, Finish> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Shared, Take, Work, Finish> Copy for Order<'_, Shared, Take, Work, Finish> {}

impl<'run, Shared, Taken, Done, Take, Work, Finish> Order<'run, Shared, Take, Work, Finish>
where
    Shared: Send,
    Take: Fn(usize, &Shared) -> Taken + Sync,
    Work: Fn(Taken) -> Done + Sync,
    Finish: Fn(usize, Done, &mut Shared) + Sync,
{
    /// Takes ready things and does them until every thing is done or a
    /// piece of work panicked.
    fn serve<'scope>(self, scope: &'scope Scope<'scope, 'run>) {
        let lock = || self.queue.lock().expect("no lock is held across a panic");
        let mut queue = lock();
        loop {
            if queue.panic.is_some() || queue.left == 0 {
                return;
            }
            let Some((_, Reverse(thing))) = queue.ready.pop() else {
                queue.idle += 1;
                queue = self
                    .wake
                    .wait(queue)
                    .expect("no lock is held across a panic");
                queue.idle -= 1;
                queue.waking = queue.waking.saturating_sub(1);
                continue;
            };
            let taken = (self.take)(thing, &queue.shared);
            drop(queue);
            let result = catch_unwind(AssertUnwindSafe(|| (self.work)(taken)));
            queue = lock();
            let result = match result {
                Ok(result) => result,
                Err(panic) => {
                    queue.panic = Some(panic);
                    self.wake.notify_all();
                    return;
                }
            };
            (self.done)(thing, result, &mut queue.shared);
            queue.left -= 1;
            for other in &self.waited_by[thing] {
                queue.waiting[*other] -= 1;
                if queue.waiting[*other] == 0 {
                    queue.ready.push((self.rank[*other], Reverse(*other)));
                }
            }
            if queue.left == 0 {
                self.wake.notify_all();
                return;
            }
            // This thread takes one; a thread waiting takes each other,
            // and one is started where none waits and the machine has
            // room.
            let others = queue.ready.len().saturating_sub(1);
            let woken = others.min(queue.idle - queue.waking);
            queue.waking += woken;
            for _ in 0..woken {
                self.wake.notify_one();
            }
            let room = self.threads - queue.started;
            for _ in 0..(others - woken).min(room) {
                queue.started += 1;
                scope.spawn(move || self.serve(scope));
            }
        }
    }
}
