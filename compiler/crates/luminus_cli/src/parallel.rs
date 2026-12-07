//! The same work over many things, on several threads, within one
//! budget of threads for the process.
//!
//! The budget: the threads at work in the process, however its work
//! nests (the checks a test runs side by side, the files each check
//! reads side by side, the modules it checks side by side). It is
//! `LUMINUS_THREADS` where that is set, or else the cores. It is held
//! as tokens, after the jobserver of GNU make: a thread that calls
//! `in_parallel` or `in_order` works on the token it runs on, the
//! caller's own, and each thread they start takes one more from the
//! budget and gives it back when it ends. A start that finds no token
//! is not made, and the caller's thread does the work; so nothing ever
//! waits for a token, and no nesting can hold the process still. An
//! inner level runs on what the outer one leaves: as the outer level's
//! threads end, the inner levels still at work take their tokens. The
//! threads at work are then at most the budget and the callers from
//! outside these two, that is the main thread or, under the harness of
//! `cargo test`, its threads (`RUST_TEST_THREADS`). A token costs one
//! atomic operation where a thread is started, and one where it ends.
//!
//! `in_parallel`: the threads take the things one at a time from a
//! shared counter, so a thread that ends a short one takes the next and
//! none waits on a slow one. Before each thing a thread starts one more
//! where the budget has a token. The results come back in the order of
//! the things, whatever the order they were made in. O(the work) over
//! the threads, and one result held for each thing.
//!
//! `in_order`: the same where a thing waits on others, a queue of the
//! things whose waits are over.

use std::any::Any;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};
use std::thread::Scope;

/// The budget of threads of this process: `LUMINUS_THREADS`, or else
/// the threads this machine runs at once.
#[must_use]
pub fn available_threads() -> usize {
    budget().threads
}

/// The threads of the process and the tokens free of them.
struct Budget {
    threads: usize,
    /// The threads that may still be started: the budget, less the
    /// thread the process starts on and those started and not ended.
    free: AtomicUsize,
}

fn budget() -> &'static Budget {
    static BUDGET: OnceLock<Budget> = OnceLock::new();
    BUDGET.get_or_init(|| {
        let set = std::env::var("LUMINUS_THREADS")
            .ok()
            .and_then(|threads| threads.trim().parse::<usize>().ok());
        let threads = set
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
            .max(1);
        Budget {
            threads,
            free: AtomicUsize::new(threads - 1),
        }
    })
}

/// A token of the budget, held by a thread started on it and given back
/// when the thread ends, by a panic too.
struct Token;

impl Token {
    /// A token, where the budget has one free.
    fn take() -> Option<Self> {
        budget()
            .free
            .try_update(Ordering::AcqRel, Ordering::Acquire, |free| {
                free.checked_sub(1)
            })
            .ok()
            .map(|_| Self)
    }
}

impl Drop for Token {
    fn drop(&mut self) {
        budget().free.fetch_add(1, Ordering::AcqRel);
    }
}

/// The result of `work` on each of `items`, in their order, made on up to
/// `threads` threads, the caller's among them, as the budget allows. A
/// panic of `work` is a panic of the caller.
pub fn in_parallel<Item: Sync, Output: Send>(
    items: &[Item],
    threads: usize,
    work: impl Fn(&Item) -> Output + Sync,
) -> Vec<Output> {
    let threads = threads.min(items.len());
    if threads <= 1 {
        return items.iter().map(work).collect();
    }
    let share = Share {
        items,
        work: &work,
        threads,
        next: &AtomicUsize::new(0),
        started: &AtomicUsize::new(1),
        made: &Mutex::new(Vec::new()),
        panic: &Mutex::new(None),
    };
    std::thread::scope(|scope| share.serve(scope));
    if let Some(panic) = share.panic.lock().expect("a lock of no panic").take() {
        std::panic::resume_unwind(panic);
    }
    let mut outputs: Vec<Option<Output>> = items.iter().map(|_| None).collect();
    for (index, output) in std::mem::take(&mut *share.made.lock().expect("a lock of no panic")) {
        outputs[index] = Some(output);
    }
    outputs
        .into_iter()
        .map(|output| output.expect("every thing was taken once"))
        .collect()
}

/// What each thread of `in_parallel` reads.
struct Share<'run, Item, Output, Work> {
    items: &'run [Item],
    work: &'run Work,
    threads: usize,
    /// The next thing to take, and the threads started, the caller's
    /// among them.
    next: &'run AtomicUsize,
    started: &'run AtomicUsize,
    /// The results, each with the index of its thing, and the first panic.
    made: &'run Mutex<Vec<(usize, Output)>>,
    panic: &'run Mutex<Option<Box<dyn Any + Send>>>,
}

impl<Item, Output, Work> Clone for Share<'_, Item, Output, Work> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Item, Output, Work> Copy for Share<'_, Item, Output, Work> {}

impl<'run, Item: Sync, Output: Send, Work: Fn(&Item) -> Output + Sync>
    Share<'run, Item, Output, Work>
{
    /// Takes things until none is left, starting a thread before each
    /// where one more may run and the budget has a token.
    // tidy(bounded): no nesting: a thread spawns the next thread of the queue, which serves on a
    // stack of its own, and no more threads are started than the budget of the process holds
    fn serve<'scope>(self, scope: &'scope Scope<'scope, 'run>) {
        let mut made = Vec::new();
        loop {
            let index = self.next.fetch_add(1, Ordering::Relaxed);
            if index >= self.items.len() {
                break;
            }
            if index + 1 < self.items.len() {
                self.start(scope);
            }
            match catch_unwind(AssertUnwindSafe(|| (self.work)(&self.items[index]))) {
                Ok(output) => made.push((index, output)),
                Err(panic) => {
                    let mut first = self.panic.lock().expect("a lock of no panic");
                    first.get_or_insert(panic);
                    break;
                }
            }
        }
        self.made.lock().expect("a lock of no panic").extend(made);
    }

    /// Starts one more thread, where fewer than `threads` run and the
    /// budget has a token.
    // tidy(bounded): no nesting: a thread of `in_parallel` spawns the next, which serves on a stack
    // of its own, and no more threads are started than the budget of the process holds
    fn start<'scope>(self, scope: &'scope Scope<'scope, 'run>) {
        let threads = self.threads;
        let counted = self
            .started
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |started| {
                (started < threads).then_some(started + 1)
            });
        if counted.is_err() {
            return;
        }
        match Token::take() {
            Some(token) => {
                scope.spawn(move || {
                    let _token = token;
                    self.serve(scope);
                });
            }
            None => {
                self.started.fetch_sub(1, Ordering::Relaxed);
            }
        }
    }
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
    /// The threads waiting for a thing (the caller's alone), those of
    /// them woken and not yet running, and the threads started and not
    /// ended, the caller's among them.
    idle: usize,
    waking: usize,
    started: usize,
    /// The threads the run started, ended or not.
    spawned: usize,
    /// The panic of a piece of work, which ends the run.
    panic: Option<Box<dyn Any + Send>>,
}

/// Does each thing after the things it waits on, on up to `threads`
/// threads, the caller's among them, as the budget allows, and gives
/// back what they share.
///
/// A thing is ready when every thing it waits on is done, and the ready
/// thing of the greatest `rank` is taken first: the caller ranks by the
/// longest chain of things that wait on it, so the critical path goes
/// first (cargo's `DependencyQueue`). `take` reads what is shared when a
/// thing is taken, `work` runs with no lock held, and `done` gives its
/// result to what is shared. A thread is started when a thing is ready,
/// no thread waits for one and the budget has a token, so a chain of
/// things starts none. A started thread that finds no thing ready ends
/// and gives its token back, for the other levels of the process; only
/// the caller's thread waits, on the token it came with. So a run starts
/// at most one thread for each thing. A panic of `work` wakes every
/// thread and is the panic of the caller.
///
/// `waits_on` lists, for each thing, the things it waits on, each once,
/// and has no cycle. Time: O(the things and their waits) besides the
/// work, and O(log of the ready things) for each. Space: O(the things).
pub(crate) fn in_order<Shared: Send, Taken, Done>(
    waits_on: &[Vec<usize>],
    rank: &[u32],
    threads: usize,
    shared: Shared,
    take: impl Fn(usize, &Shared) -> Taken + Sync,
    work: impl Fn(Taken) -> Done + Sync,
    done: impl Fn(usize, Done, &mut Shared) + Sync,
) -> Shared {
    ordered(waits_on, rank, threads, shared, take, work, done).0
}

/// `in_order`, and how many threads it started.
fn ordered<Shared: Send, Taken, Done>(
    waits_on: &[Vec<usize>],
    rank: &[u32],
    threads: usize,
    shared: Shared,
    take: impl Fn(usize, &Shared) -> Taken + Sync,
    work: impl Fn(Taken) -> Done + Sync,
    done: impl Fn(usize, Done, &mut Shared) + Sync,
) -> (Shared, usize) {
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
        spawned: 0,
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
    std::thread::scope(|scope| order.serve(scope, true));
    let queue = queue.into_inner().expect("no lock is held across a panic");
    if let Some(panic) = queue.panic {
        std::panic::resume_unwind(panic);
    }
    (queue.shared, queue.spawned)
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
    /// piece of work panicked; a thread that is not the caller's ends
    /// where no thing is ready.
    fn serve<'scope>(self, scope: &'scope Scope<'scope, 'run>, caller: bool) {
        let lock = || self.queue.lock().expect("no lock is held across a panic");
        let mut queue = lock();
        loop {
            if queue.panic.is_some() || queue.left == 0 {
                return;
            }
            let Some((_, Reverse(thing))) = queue.ready.pop() else {
                if !caller {
                    queue.started -= 1;
                    return;
                }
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
            // and one is started where none waits, the run has room and
            // the budget a token.
            let others = queue.ready.len().saturating_sub(1);
            let woken = others.min(queue.idle - queue.waking);
            queue.waking += woken;
            for _ in 0..woken {
                self.wake.notify_one();
            }
            let room = self.threads - queue.started;
            for _ in 0..(others - woken).min(room) {
                let Some(token) = Token::take() else {
                    break;
                };
                queue.started += 1;
                queue.spawned += 1;
                scope.spawn(move || {
                    let _token = token;
                    self.serve(scope, false);
                });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{available_threads, ordered};

    /// The threads `in_order` starts over things that each wait on those
    /// `waits_on` lists. Whether a thread is started is decided under the
    /// lock where a thing is done, before any started thread runs, and no
    /// other test of this binary takes tokens of the budget: so the count
    /// is the rule's, whatever the threads then do and however long.
    fn threads_started(waits_on: &[Vec<usize>]) -> usize {
        let rank = vec![0; waits_on.len()];
        let (done, started) = ordered(
            waits_on,
            &rank,
            available_threads(),
            0usize,
            |_, _| (),
            |()| (),
            |_, (), done| *done += 1,
        );
        assert_eq!(done, waits_on.len());
        started
    }

    /// A chain of things starts no thread: each is ready only once the one
    /// before is done, so no thing is ready beside the one the caller
    /// takes. Things side by side start one where the budget has a token,
    /// so the count can tell the two apart.
    #[test]
    fn a_chain_of_things_starts_no_thread() {
        let chain: Vec<Vec<usize>> = (0..2000)
            .map(|thing| if thing == 0 { vec![] } else { vec![thing - 1] })
            .collect();
        assert_eq!(threads_started(&chain), 0);
        if available_threads() > 1 {
            let side_by_side: Vec<Vec<usize>> = vec![Vec::new(); 64];
            assert!(threads_started(&side_by_side) > 0);
        }
    }
}
