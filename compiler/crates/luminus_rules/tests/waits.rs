//! `#[waits]` and the run it runs in: each shape of a body in start form
//! gives what the same body gives as one coroutine (`#[waits(whole)]`),
//! asks the same questions in the same order, whether the calls it
//! awaits end at once or wait; and a paused run is taken up anywhere, as
//! often as it is copied.

#![feature(coroutines, coroutine_clone)]

use luminus_rules::{
    Asking, Driven, Kept, Paused, Question, Refusal, Reply, Value, ValueId, Values, Verb, ask,
    coroutines_begun, drive, lists_alive, take_up, waits,
};

/// The question the tests wait on: its answer is ten times its number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Tenfold(u32);

impl Value for Tenfold {
    fn id(self) -> ValueId {
        u64::from(self.0).id()
    }
    fn of(id: ValueId) -> Self {
        Tenfold(u32::try_from(u64::of(id)).expect("a number of 32 bits"))
    }
}

impl Question for Tenfold {
    type Answer = u32;
    fn join(self, first: u32, second: u32) -> Option<u32> {
        (first == second).then_some(first)
    }
}

/// The number a verb asks of, and the engine's reply to it.
fn replied(verb: Verb) -> (u32, Reply) {
    let Verb::Ask(Asking::Ruled(asked, _)) = verb else {
        panic!("the tests ask and do nothing else: {verb:?}")
    };
    let Tenfold(number) = Tenfold::of(asked.value);
    (number, Reply::Answer(Ok((number * 10).id())))
}

/// What `driven` comes to, each verb replied to: its value, and the
/// numbers asked of, in order.
fn finished<T>(kept: &Kept, mut driven: Driven<'_, T>) -> (T, Vec<u32>) {
    let mut asked = Vec::new();
    loop {
        match driven {
            Driven::Done(value) => return (value, asked),
            Driven::Waits(verb, paused) => {
                let (number, reply) = replied(verb);
                asked.push(number);
                driven = take_up(kept, paused, reply);
            }
        }
    }
}

/// Ten times `number`: asked, where `waits`, so the run waits for it;
/// computed at once otherwise.
#[waits]
fn tenfold(number: u32, waits: bool) -> u32 {
    if waits {
        ask(Tenfold(number))
            .await
            .expect("the tests refuse nothing")
    } else {
        number * 10
    }
}

/// Ten times `number`, refused where it is more than 900.
#[waits]
fn checked(number: u32, waits: bool) -> Result<u32, Refusal> {
    if number > 90 {
        return Err(luminus_rules::refusal(number));
    }
    Ok(tenfold(number, waits).await)
}

/// Each function twice: in start form, and as one coroutine.
macro_rules! both {
    ($(fn $name:ident / $whole:ident($($parameter:ident: $type:ty),*) -> $returns:ty $body:block)*) => {
        $(
            #[waits]
            fn $name($($parameter: $type),*) -> $returns $body
            #[waits(whole)]
            fn $whole($($parameter: $type),*) -> $returns $body
        )*
    };
}

both! {
    fn prefix / prefix_whole(number: u32, waits: bool) -> u32 {
        let first = number + 1;
        let second = first * 2;
        let asked = tenfold(second, waits).await;
        asked + first
    }

    fn two_awaits / two_awaits_whole(number: u32, waits: bool) -> u32 {
        let first = tenfold(number, waits).await;
        let second = tenfold(first + 1, waits).await;
        first + second
    }

    fn forward / forward_whole(number: u32, waits: bool) -> u32 {
        let next = number + 3;
        tenfold(next, waits).await
    }

    fn early_return / early_return_whole(number: u32, waits: bool) -> u32 {
        if number == 0 {
            return 99;
        }
        if number % 2 == 0 {
            return tenfold(number, waits).await;
        }
        let asked = tenfold(number + 1, waits).await;
        if asked > 50 {
            return asked;
        }
        asked + 1
    }

    fn if_value / if_value_whole(number: u32, waits: bool) -> u32 {
        if number % 2 == 0 {
            tenfold(number, waits).await + 1
        } else if number % 3 == 0 {
            number
        } else {
            let doubled = number * 2;
            tenfold(doubled, waits).await
        }
    }

    fn if_bound / if_bound_whole(number: u32, waits: bool) -> u32 {
        let base = number * 3;
        let chosen = if number % 2 == 0 { tenfold(base, waits).await } else { base };
        let more = chosen + 1;
        more + tenfold(more, waits).await
    }

    fn if_without_else / if_without_else_whole(number: u32, waits: bool) -> u32 {
        let mut total = number;
        if number > 2 {
            total += tenfold(number, waits).await;
        }
        total * 2
    }

    fn match_arms / match_arms_whole(number: u32, waits: bool) -> u32 {
        let picked = match number % 4 {
            0 => tenfold(number, waits).await,
            1 => {
                let doubled = number * 2;
                tenfold(doubled, waits).await + doubled
            }
            2 => number + 100,
            other => other,
        };
        let after = picked + 7;
        match after % 2 {
            0 => after,
            _ => tenfold(after, waits).await,
        }
    }

    fn match_guard / match_guard_whole(number: u32, waits: bool) -> u32 {
        match Some(number) {
            Some(small) if small < 3 => tenfold(small, waits).await,
            Some(large) => large + tenfold(1, waits).await,
            None => 0,
        }
    }

    fn nested_branches / nested_branches_whole(number: u32, waits: bool) -> u32 {
        let outer = if number > 1 {
            match number % 3 {
                0 => tenfold(number, waits).await,
                _ => number,
            }
        } else {
            tenfold(5, waits).await
        };
        outer + 1
    }

    fn shadowing / shadowing_whole(number: u32, waits: bool) -> u32 {
        let kept = number + 1;
        let chosen = match number % 2 {
            0 => {
                let kept = 1000;
                tenfold(kept, waits).await
            }
            _ => 0,
        };
        kept + chosen
    }

    fn for_range / for_range_whole(number: u32, waits: bool) -> u32 {
        let mut total = 0;
        for index in 0..number {
            if index == 5 {
                continue;
            }
            total += tenfold(index, waits).await;
        }
        total
    }

    fn for_slice / for_slice_whole(number: u32, waits: bool) -> u32 {
        let mut total = 0;
        'items: for item in &[0_u32, 1, 2] {
            for inner in 0..2_u32 {
                if *item + inner > 2 {
                    break 'items;
                }
                total += tenfold(number + *item + inner, waits).await;
            }
        }
        total
    }

    fn while_loop / while_loop_whole(number: u32, waits: bool) -> u32 {
        let mut left = number;
        let mut total = 0;
        while left > 0 {
            total += tenfold(left, waits).await;
            left /= 2;
        }
        total
    }

    fn loop_break / loop_break_whole(number: u32, waits: bool) -> u32 {
        let mut count = 0;
        let found = loop {
            let asked = tenfold(count, waits).await;
            if asked >= number {
                break asked;
            }
            count += 1;
        };
        found + count
    }

    fn tries / tries_whole(number: u32, waits: bool) -> Result<u32, Refusal> {
        let lowered = number.checked_sub(1).ok_or(luminus_rules::refusal(0_u32))?;
        let first = checked(lowered, waits).await?;
        let second = checked(first / 10 + 1, waits).await?;
        Ok(first + second)
    }

    fn tail_try / tail_try_whole(number: u32, waits: bool) -> Result<u32, Refusal> {
        Ok(checked(number, waits).await? + 1)
    }

    fn option_try / option_try_whole(number: u32, waits: bool) -> Option<u32> {
        let lowered = number.checked_sub(2)?;
        let asked = tenfold(lowered, waits).await;
        asked.checked_sub(15)
    }

    fn closures / closures_whole(number: u32, waits: bool) -> u32 {
        let lowered = |value: u32| -> Option<u32> {
            let less = value.checked_sub(1)?;
            Some(less)
        };
        let each = |value: u32| {
            if value > 3 {
                return value;
            }
            value + 1
        };
        let start = lowered(number).unwrap_or(0);
        let asked = {
            let inner = each(start);
            tenfold(inner, waits).await
        };
        asked + each(asked)
    }

    fn not_first / not_first_whole(number: u32, waits: bool) -> u32 {
        let total = number + tenfold(number, waits).await;
        assert_eq!(tenfold(1, waits).await, 10);
        let labeled = 'block: {
            if number > 4 {
                break 'block tenfold(4, waits).await;
            }
            number
        };
        let words = format!("{}", tenfold(2, waits).await);
        total + u32::try_from(words.len()).expect("a few digits") + labeled
    }

    fn short_circuit / short_circuit_whole(number: u32, waits: bool) -> u32 {
        let large = number > 2 && tenfold(number, waits).await > 40;
        if large { 1 } else { 0 }
    }

    fn after_names / after_names_whole(number: u32, waits: bool) -> u32 {
        let mut total = number;
        total += tenfold(number, waits).await;
        let pair = (total, tenfold(total, waits).await);
        pair.0 + pair.1
    }

    fn borrow_at_split / borrow_at_split_whole(number: u32, waits: bool) -> u32 {
        let local = [number, number + 1];
        let first = &local[1];
        let total = *first + tenfold(number, waits).await;
        total + 1
    }

    fn branch_on_borrow / branch_on_borrow_whole(number: u32, waits: bool) -> u32 {
        let kept = if number > 1 { Some(number) } else { None };
        let found = match &kept {
            Some(value) => *value + tenfold(number, waits).await,
            None => 0,
        };
        found + 1
    }

    fn unset / unset_whole(number: u32, waits: bool) -> u32 {
        let later;
        if number > 1 {
            later = tenfold(number, waits).await;
        } else {
            later = 3;
        }
        later + 1
    }
}

/// A function that awaits nothing, and one whose items are used before
/// they are written.
#[waits]
fn plain(number: u32) -> u32 {
    number + 1
}

#[waits]
fn with_items(number: u32, waits: bool) -> u32 {
    let asked = tenfold(twice(number), waits).await;
    fn twice(value: u32) -> u32 {
        value * 2
    }
    twice(asked)
}

/// A recursion deeper than frames run nested in place: past the depth,
/// calls wait for the driver.
#[waits]
fn deep(number: u32, waits: bool) -> u32 {
    if number == 0 {
        return tenfold(1, waits).await;
    }
    let below = deep(number - 1, waits).await;
    below + 1
}

/// A generic function, a method, a borrow read only in the plain part,
/// and a borrow of the world a frame keeps.
#[waits]
fn generic<T: Copy + Into<u32>>(number: T, waits: bool) -> u32 {
    let asked = tenfold(number.into(), waits).await;
    asked + 1
}

#[derive(Clone, Copy)]
struct Thing(u32);

impl Thing {
    #[waits]
    fn method(self, waits: bool) -> u32 {
        let asked = tenfold(self.0, waits).await;
        asked + self.0
    }
}

#[waits]
fn borrowed(items: &[u32], waits: bool) -> u32 {
    let total: u32 = items.iter().sum();
    let asked = tenfold(total, waits).await;
    asked + 1
}

#[waits]
fn kept_borrow<'w>(world: &'w [u32], waits: bool) -> u32 {
    let asked = tenfold(world[0], waits).await;
    asked + world[1]
}

/// Runs `$start` and `$whole` on each input, both with calls that end at
/// once and with calls that wait, and compares what they give and ask.
/// Where nothing waits, the start form begins `$begun` coroutines over
/// all the inputs, and never more than the whole body does.
macro_rules! alike {
    ($start:ident, $whole:ident, $inputs:expr, begun $begun:expr) => {{
        let kept = Kept::new();
        let (mut begun, mut begun_whole) = (0, 0);
        for number in $inputs {
            for waits in [false, true] {
                let before = coroutines_begun();
                let started = finished(&kept, drive(&kept, $start(number, waits)));
                let between = coroutines_begun();
                let whole = finished(&kept, drive(&kept, $whole(number, waits)));
                if !waits {
                    begun += between - before;
                    begun_whole += coroutines_begun() - between;
                    assert!(started.1.is_empty(), "nothing is asked where nothing waits");
                }
                assert_eq!(
                    started,
                    whole,
                    "{} on {number}, waiting {waits}",
                    stringify!($start)
                );
            }
        }
        eprintln!("{} begun {begun} whole {begun_whole}", stringify!($start));
        assert!(
            begun <= begun_whole,
            "{}: the start form begins more",
            stringify!($start)
        );
        assert_eq!(begun, $begun, "{}: coroutines begun", stringify!($start));
    }};
}

#[test]
fn a_plain_prefix_runs_before_the_first_await() {
    alike!(prefix, prefix_whole, 0..4, begun 0);
    alike!(two_awaits, two_awaits_whole, 0..4, begun 4);
}

#[test]
fn a_tail_await_and_an_early_return_hand_back_the_callee() {
    alike!(forward, forward_whole, 0..4, begun 0);
    alike!(early_return, early_return_whole, 0..8, begun 0);
}

#[test]
fn each_branch_of_an_if_is_formed_on_its_own() {
    alike!(if_value, if_value_whole, 0..8, begun 0);
    alike!(if_bound, if_bound_whole, 0..6, begun 6);
    alike!(if_without_else, if_without_else_whole, 0..5, begun 0);
    alike!(nested_branches, nested_branches_whole, 0..7, begun 0);
}

#[test]
fn each_arm_of_a_match_is_formed_on_its_own() {
    alike!(match_arms, match_arms_whole, 0..9, begun 0);
    alike!(match_guard, match_guard_whole, 0..5, begun 0);
}

#[test]
fn a_branch_that_would_shadow_what_follows_is_not_taken_apart() {
    alike!(shadowing, shadowing_whole, 0..4, begun 4);
}

#[test]
fn a_loop_that_awaits_goes_over_a_copy_iterator() {
    alike!(for_range, for_range_whole, 0..8, begun 8);
    alike!(for_slice, for_slice_whole, 0..4, begun 4);
    alike!(while_loop, while_loop_whole, 0..9, begun 9);
    alike!(loop_break, loop_break_whole, [0, 15, 40], begun 3);
}

#[test]
fn a_question_mark_hands_back_what_does_not_go_on() {
    alike!(tries, tries_whole, [0, 1, 5, 8, 9, 30], begun 5);
    alike!(tail_try, tail_try_whole, [3, 95], begun 0);
    alike!(option_try, option_try_whole, [0, 1, 2, 3, 9], begun 0);
}

#[test]
fn closures_and_blocks_keep_their_own_code() {
    alike!(closures, closures_whole, 0..6, begun 0);
}

#[test]
fn what_is_not_taken_apart_runs_as_one_coroutine() {
    alike!(not_first, not_first_whole, 0..7, begun 7);
    alike!(unset, unset_whole, 0..3, begun 3);
}

#[test]
fn a_borrow_of_the_plain_part_named_after_the_split_makes_one_coroutine() {
    alike!(borrow_at_split, borrow_at_split_whole, 0..3, begun 3);
    alike!(branch_on_borrow, branch_on_borrow_whole, 0..4, begun 4);
}

#[test]
fn what_runs_before_a_first_await_stays_before_it() {
    alike!(short_circuit, short_circuit_whole, 0..6, begun 6);
    alike!(after_names, after_names_whole, 0..3, begun 3);
}

#[test]
fn the_other_shapes_run() {
    let kept = Kept::new();
    assert_eq!(finished(&kept, drive(&kept, plain(4))), (5, vec![]));
    for waits in [false, true] {
        assert_eq!(finished(&kept, drive(&kept, with_items(3, waits))).0, 120);
        assert_eq!(finished(&kept, drive(&kept, generic(3_u8, waits))).0, 31);
        assert_eq!(finished(&kept, drive(&kept, Thing(2).method(waits))).0, 22);
        let items = vec![1, 2, 3];
        assert_eq!(finished(&kept, drive(&kept, borrowed(&items, waits))).0, 61);
        assert_eq!(
            finished(&kept, drive(&kept, kept_borrow(&items, waits))).0,
            12
        );
    }
}

#[test]
fn a_recursion_deeper_than_the_native_frames_waits_for_the_driver() {
    let kept = Kept::new();
    for waits in [false, true] {
        let (value, asked) = finished(&kept, drive(&kept, deep(500, waits)));
        assert_eq!(value, 510);
        assert_eq!(asked.len(), usize::from(waits));
    }
}

/// Two questions in turn: what each copy of a pause is taken up with
/// decides what it gives.
#[waits]
fn two_questions(number: u32) -> u32 {
    let first = tenfold(number, true).await;
    let second = tenfold(number + 1, true).await;
    first * 1000 + second
}

#[test]
fn each_copy_of_a_paused_run_is_taken_up_on_its_own() {
    let kept = Kept::new();
    let Driven::Waits(verb, paused) = drive(&kept, two_questions(4)) else {
        panic!("the run waits on its first question")
    };
    assert_eq!(replied(verb).0, 4);
    let copy = paused;
    let ended = |paused: Paused<'_, u32>, reply: u32| {
        let driven = take_up(&kept, paused, Reply::Answer(Ok(reply.id())));
        finished(&kept, driven)
    };
    assert_eq!(ended(copy, 7), (7050, vec![5]));
    assert_eq!(ended(paused, 9), (9050, vec![5]));
    assert_eq!(ended(copy, 7), (7050, vec![5]));
}

/// The rest of a paused run, taken up from inside another run, where the
/// stacks stand higher.
#[waits]
fn host<'k>(kept: &'k Kept, paused: Paused<'k, u32>, waits: bool) -> u32 {
    let asked = tenfold(1, waits).await;
    let inner = finished(kept, take_up(kept, paused, Reply::Answer(Ok(70_u32.id())))).0;
    asked + inner
}

#[test]
fn a_paused_run_is_taken_up_where_the_stacks_stand_higher() {
    let kept = Kept::new();
    let Driven::Waits(_, paused) = drive(&kept, two_questions(4)) else {
        panic!("the run waits on its first question")
    };
    for waits in [false, true] {
        let (value, _) = finished(&kept, drive(&kept, host(&kept, paused, waits)));
        assert_eq!(value, 10 + 70_050);
    }
}

/// A frame that panics after the run began a coroutine.
#[waits]
fn panics(number: u32, waits: bool) -> u32 {
    let first = tenfold(number, waits).await;
    let second = tenfold(first, waits).await;
    assert!(second == 0, "a frame panics");
    first
}

#[test]
fn a_panic_in_a_frame_leaves_the_stacks_as_they_were() {
    let kept = Kept::new();
    for waits in [false, true] {
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            finished(&kept, drive(&kept, panics(1, waits)))
        }));
        assert!(panicked.is_err());
        assert_eq!(
            finished(&kept, drive(&kept, two_awaits(2, true))),
            (230, vec![2, 21])
        );
    }
}

/// The items of a list kept across waits: made in the plain part, grown
/// across `.await`s, read item by item and as a slice.
#[waits]
fn listed(number: u32, waits: bool) -> u32 {
    let list: Values<u32> = Values::of(run, &[number, number + 1]);
    for index in 0..number {
        let asked = tenfold(index, waits).await;
        list.push(run, asked);
    }
    let mut total = 0;
    for item in list {
        total += tenfold(item, waits).await;
    }
    let slice: u32 = list.read(&run).iter().sum();
    total + slice + u32::try_from(list.len()).expect("a few items")
}

/// A callee that grows the list its caller made, after making lists of
/// its own, so the list is copied to the top and, when the callee ends,
/// down again.
#[waits]
fn grows(list: Values<u32>, count: u32, waits: bool) -> u32 {
    let mine: Values<u32> = Values::new(run);
    mine.push(run, 7);
    for index in 0..count {
        let asked = tenfold(index, waits).await;
        list.push(run, asked + mine.get(0));
    }
    mine.len() as u32
}

#[waits]
fn grown(count: u32, waits: bool) -> u32 {
    let list: Values<u32> = Values::of(run, &[1, 2, 3]);
    let made = grows(list, count, waits).await;
    let after: Values<u32> = Values::of(run, &[1000; 8]);
    let mut total = made;
    for index in 0..list.len() {
        total = total.wrapping_mul(3).wrapping_add(list.get(index));
    }
    total + after.get(7)
}

/// A recursion that hands each level a list its caller made: the frames
/// of every level keep theirs while the bottom waits.
#[waits]
fn walked(depth: u32, below: Values<u32>, waits: bool) -> u32 {
    let mine: Values<u32> = Values::of(run, below.read(&run));
    mine.push(run, depth);
    if depth == 0 {
        let asked = tenfold(mine.len() as u32, waits).await;
        return asked + mine.read(&run).iter().sum::<u32>();
    }
    let deeper = walked(depth - 1, mine, waits).await;
    deeper + mine.get(mine.len() - 1)
}

#[waits]
fn walk(depth: u32, waits: bool) -> u32 {
    let start: Values<u32> = Values::new(run);
    walked(depth, start, waits).await
}

#[test]
fn a_list_crosses_awaits_and_is_freed_with_its_frame() {
    let kept = Kept::new();
    for waits in [false, true] {
        let before = lists_alive();
        let (value, _) = finished(&kept, drive(&kept, listed(3, waits)));
        let items = [3, 4, 0, 10, 20];
        let expected: u32 =
            items.iter().map(|item| item * 10).sum::<u32>() + items.iter().sum::<u32>() + 5;
        assert_eq!(value, expected);
        assert_eq!(lists_alive(), before, "the run's lists are freed");
    }
}

#[test]
fn a_callee_grows_the_list_its_caller_made() {
    let kept = Kept::new();
    for waits in [false, true] {
        for count in [0, 1, 5, 40] {
            let mut expected: u32 = 1;
            let items: Vec<u32> = [1, 2, 3]
                .into_iter()
                .chain((0..count).map(|index| index * 10 + 7))
                .collect();
            for item in &items {
                expected = expected.wrapping_mul(3_u32).wrapping_add(*item);
            }
            let (value, _) = finished(&kept, drive(&kept, grown(count, waits)));
            assert_eq!(
                value,
                expected.wrapping_add(1000),
                "count {count}, waiting {waits}"
            );
            assert_eq!(lists_alive(), 0);
        }
    }
}

#[test]
fn a_recursion_hands_its_lists_down() {
    let kept = Kept::new();
    for waits in [false, true] {
        for depth in [0, 3, 200] {
            let (value, asked) = finished(&kept, drive(&kept, walk(depth, waits)));
            let levels: u32 = (0..=depth).sum();
            assert_eq!(value, (depth + 1) * 10 + levels * 2, "depth {depth}");
            assert_eq!(asked.len(), usize::from(waits));
            assert_eq!(lists_alive(), 0);
        }
    }
}

/// A list made before a pause and read after it.
#[waits]
fn listed_across_pause(number: u32) -> u32 {
    let list: Values<u32> = Values::of(run, &[number; 3]);
    let first = tenfold(number, true).await;
    list.push(run, first);
    let second = tenfold(number + 1, true).await;
    list.push(run, second);
    list.read(&run).iter().sum()
}

#[test]
fn a_paused_run_keeps_its_lists_in_every_copy() {
    let kept = Kept::new();
    let Driven::Waits(_, paused) = drive(&kept, listed_across_pause(2)) else {
        panic!("the run waits on its first question")
    };
    assert_eq!(lists_alive(), 0, "a pause leaves no list on the stacks");
    for reply in [100, 7, 100] {
        let driven = take_up(&kept, paused, Reply::Answer(Ok(reply.id())));
        assert_eq!(finished(&kept, driven), (6 + reply + 30, vec![3]));
        assert_eq!(lists_alive(), 0);
    }
}

/// A paused run with lists, taken up from inside another run with lists of
/// its own, where both stacks stand higher.
#[waits]
fn host_with_lists<'k>(kept: &'k Kept, paused: Paused<'k, u32>, waits: bool) -> u32 {
    let own: Values<u32> = Values::of(run, &[5; 6]);
    let asked = tenfold(1, waits).await;
    let inner = finished(kept, take_up(kept, paused, Reply::Answer(Ok(40_u32.id())))).0;
    asked + inner + own.read(&run).iter().sum::<u32>()
}

#[test]
fn a_paused_run_with_lists_is_taken_up_where_the_stacks_stand_higher() {
    let kept = Kept::new();
    let Driven::Waits(_, paused) = drive(&kept, listed_across_pause(2)) else {
        panic!("the run waits on its first question")
    };
    for waits in [false, true] {
        let (value, _) = finished(&kept, drive(&kept, host_with_lists(&kept, paused, waits)));
        assert_eq!(value, 10 + (6 + 40 + 30) + 30);
        assert_eq!(lists_alive(), 0);
    }
}
