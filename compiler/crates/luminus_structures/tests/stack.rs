//! The growing stack through its public interface: a recursion deeper
//! than any thread's stack, the limit, a panic passed on, work that is
//! not `Send` handed over, and a boundary crossed at every turn of a
//! loop.

use std::rc::Rc;

use luminus_structures::{GrowingStack, Stacks, deeper};

struct Walk {
    stack: GrowingStack,
    visited: u64,
}

/// A level that keeps a kilobyte on the stack.
fn descend(walk: &mut Walk, depth: u64) -> Option<u64> {
    let block = std::hint::black_box([depth; 128]);
    walk.visited += 1;
    if depth == 0 {
        return Some(0);
    }
    let below = deeper(
        walk,
        |walk| &mut walk.stack,
        |walk| descend(walk, depth - 1),
    )??;
    Some(below + block[0] - block[127] + 1)
}

#[test]
fn a_recursion_goes_deeper_than_the_stack_of_its_thread() {
    let mut walk = Walk {
        stack: GrowingStack::new(4 << 30, Stacks::default()),
        visited: 0,
    };
    // More than a gigabyte of frames.
    assert_eq!(descend(&mut walk, 1_000_000), Some(1_000_000));
    assert_eq!(walk.visited, 1_000_001);
    // The stacks are there for a second walk.
    assert_eq!(descend(&mut walk, 1_000_000), Some(1_000_000));
}

#[test]
fn a_recursion_is_refused_at_its_limit() {
    let mut walk = Walk {
        stack: GrowingStack::new(24 << 20, Stacks::default()),
        visited: 0,
    };
    assert_eq!(descend(&mut walk, 10_000), Some(10_000));
    assert_eq!(descend(&mut walk, 1_000_000), None);
    // What was refused left the stacks as they were.
    assert_eq!(descend(&mut walk, 10_000), Some(10_000));
}

#[test]
fn a_panic_on_a_grown_stack_goes_on_in_the_caller() {
    fn fall(walk: &mut Walk, depth: u64) {
        let block = std::hint::black_box([depth; 128]);
        assert!(depth != 0, "the bottom");
        deeper(walk, |walk| &mut walk.stack, |walk| fall(walk, depth - 1));
        std::hint::black_box(block);
    }
    let caught = std::panic::catch_unwind(|| {
        let mut walk = Walk {
            stack: GrowingStack::new(1 << 30, Stacks::default()),
            visited: 0,
        };
        fall(&mut walk, 20_000);
    });
    let panic = caught.expect_err("the walk panics");
    assert_eq!(panic.downcast_ref::<&str>(), Some(&"the bottom"));
}

#[test]
fn work_that_is_not_send_is_handed_over() {
    struct Shared {
        stack: GrowingStack,
        seen: Rc<std::cell::Cell<u64>>,
    }
    fn count(shared: &mut Shared, depth: u64) {
        let block = std::hint::black_box([depth; 128]);
        shared.seen.set(shared.seen.get() + 1);
        if depth > 0 {
            deeper(
                shared,
                |shared| &mut shared.stack,
                |shared| count(shared, depth - 1),
            );
        }
        std::hint::black_box(block);
    }
    let seen = Rc::new(std::cell::Cell::new(0));
    let mut shared = Shared {
        stack: GrowingStack::new(1 << 30, Stacks::default()),
        seen: Rc::clone(&seen),
    };
    count(&mut shared, 50_000);
    assert_eq!(seen.get(), 50_001);
}

#[test]
fn a_loop_at_a_boundary_crosses_it_at_every_turn() {
    /// Goes down until the next level would cross, then loops there.
    fn to_the_boundary(walk: &mut Walk, turns: u64, crossed: bool) -> u64 {
        let block = std::hint::black_box([turns; 128]);
        let at = std::thread::current().id();
        let mut total = block[0] - block[127];
        if crossed {
            return 1;
        }
        let next = deeper(
            walk,
            |walk| &mut walk.stack,
            |_| std::thread::current().id(),
        );
        if next == Some(at) {
            total += deeper(
                walk,
                |walk| &mut walk.stack,
                |walk| to_the_boundary(walk, turns, false),
            )
            .expect("within the limit");
        } else {
            for _ in 0..turns {
                total += deeper(
                    walk,
                    |walk| &mut walk.stack,
                    |walk| to_the_boundary(walk, turns, true),
                )
                .expect("within the limit");
            }
        }
        total
    }
    let mut walk = Walk {
        stack: GrowingStack::new(1 << 30, Stacks::default()),
        visited: 0,
    };
    let started = std::time::Instant::now();
    assert_eq!(to_the_boundary(&mut walk, 100_000, false), 100_000);
    eprintln!("a crossing: {:?}", started.elapsed() / 100_000);
}
