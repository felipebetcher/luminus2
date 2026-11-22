//! `#[waits]` and the run it runs in: each shape of a body gives the same
//! value whether the calls it awaits end at once or wait, and asks only
//! where they wait; and a paused run is taken up anywhere, as often as it
//! is copied.

#![feature(coroutines, coroutine_clone)]

use luminus_rules::{
    Asking, Driven, Kept, Owned, Paused, Question, Refusal, Region, Reply, Value, ValueId, Values,
    Verb, ask, drive, lists_alive, owned_alive, region_measure, take_up, waits,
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
fn finished<'kept, T>(kept: &'kept Kept, mut driven: Driven<'kept, T>) -> (T, Vec<u32>) {
    let mut asked = Vec::new();
    loop {
        match driven {
            Driven::Done(value, (), _) => return (value, asked),
            Driven::Waits(verb, paused) => {
                let (number, reply) = replied(verb);
                asked.push(number);
                driven = take_up(kept, paused, reply);
            }
            Driven::Spent(()) => panic!("the tests give every run all the fuel"),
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

/// The shapes of a body, each a waiting function.
macro_rules! shapes {
    ($(fn $name:ident($($parameter:ident: $type:ty),*) -> $returns:ty $body:block)*) => {
        $(
            #[waits]
            fn $name($($parameter: $type),*) -> $returns $body
        )*
    };
}

shapes! {
    fn prefix(number: u32, waits: bool) -> u32 {
        let first = number + 1;
        let second = first * 2;
        let asked = tenfold(second, waits).await;
        asked + first
    }

    fn two_awaits(number: u32, waits: bool) -> u32 {
        let first = tenfold(number, waits).await;
        let second = tenfold(first + 1, waits).await;
        first + second
    }

    fn forward(number: u32, waits: bool) -> u32 {
        let next = number + 3;
        tenfold(next, waits).await
    }

    fn early_return(number: u32, waits: bool) -> u32 {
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

    fn if_value(number: u32, waits: bool) -> u32 {
        if number % 2 == 0 {
            tenfold(number, waits).await + 1
        } else if number % 3 == 0 {
            number
        } else {
            let doubled = number * 2;
            tenfold(doubled, waits).await
        }
    }

    fn if_bound(number: u32, waits: bool) -> u32 {
        let base = number * 3;
        let chosen = if number % 2 == 0 { tenfold(base, waits).await } else { base };
        let more = chosen + 1;
        more + tenfold(more, waits).await
    }

    fn if_without_else(number: u32, waits: bool) -> u32 {
        let mut total = number;
        if number > 2 {
            total += tenfold(number, waits).await;
        }
        total * 2
    }

    fn match_arms(number: u32, waits: bool) -> u32 {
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

    fn match_guard(number: u32, waits: bool) -> u32 {
        match Some(number) {
            Some(small) if small < 3 => tenfold(small, waits).await,
            Some(large) => large + tenfold(1, waits).await,
            None => 0,
        }
    }

    fn nested_branches(number: u32, waits: bool) -> u32 {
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

    fn shadowing(number: u32, waits: bool) -> u32 {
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

    fn for_range(number: u32, waits: bool) -> u32 {
        let mut total = 0;
        for index in 0..number {
            if index == 5 {
                continue;
            }
            total += tenfold(index, waits).await;
        }
        total
    }

    fn for_slice(number: u32, waits: bool) -> u32 {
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

    fn while_loop(number: u32, waits: bool) -> u32 {
        let mut left = number;
        let mut total = 0;
        while left > 0 {
            total += tenfold(left, waits).await;
            left /= 2;
        }
        total
    }

    fn loop_break(number: u32, waits: bool) -> u32 {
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

    fn tries(number: u32, waits: bool) -> Result<u32, Refusal> {
        let lowered = number.checked_sub(1).ok_or(luminus_rules::refusal(0_u32))?;
        let first = checked(lowered, waits).await?;
        let second = checked(first / 10 + 1, waits).await?;
        Ok(first + second)
    }

    fn tail_try(number: u32, waits: bool) -> Result<u32, Refusal> {
        Ok(checked(number, waits).await? + 1)
    }

    fn option_try(number: u32, waits: bool) -> Option<u32> {
        let lowered = number.checked_sub(2)?;
        let asked = tenfold(lowered, waits).await;
        asked.checked_sub(15)
    }

    fn closures(number: u32, waits: bool) -> u32 {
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

    fn not_first(number: u32, waits: bool) -> u32 {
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

    fn short_circuit(number: u32, waits: bool) -> u32 {
        let large = number > 2 && tenfold(number, waits).await > 40;
        if large { 1 } else { 0 }
    }

    fn after_names(number: u32, waits: bool) -> u32 {
        let mut total = number;
        total += tenfold(number, waits).await;
        let pair = (total, tenfold(total, waits).await);
        pair.0 + pair.1
    }

    fn borrow_before_wait(number: u32, waits: bool) -> u32 {
        let local = [number, number + 1];
        let first = &local[1];
        let total = *first + tenfold(number, waits).await;
        total + 1
    }

    fn branch_on_borrow(number: u32, waits: bool) -> u32 {
        let kept = if number > 1 { Some(number) } else { None };
        let found = match &kept {
            Some(value) => *value + tenfold(number, waits).await,
            None => 0,
        };
        found + 1
    }

    fn unset(number: u32, waits: bool) -> u32 {
        let later;
        if number > 1 {
            later = tenfold(number, waits).await;
        } else {
            later = 3;
        }
        later + 1
    }

    fn autoref_borrow(number: u32, waits: bool) -> u32 {
        let local = [number, number + 1];
        let first = local.first().expect("an item");
        let total = *first + tenfold(number, waits).await;
        total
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

/// A generic function, a method, and a borrow of the world a frame keeps.
#[waits]
fn generic<T: Copy + luminus_rules::Shareable + Into<u32>>(number: T, waits: bool) -> u32 {
    let asked = tenfold(number.into(), waits).await;
    asked + 1
}

/// A callee whose value is no `Copy`, awaited by a frame that waits
/// again after it: the value is not kept across that wait.
#[waits]
fn items_of(number: u32, waits: bool) -> Vec<u32> {
    let asked = tenfold(number, waits).await;
    vec![asked, number]
}

#[waits]
fn summed_items(number: u32, waits: bool) -> u32 {
    let total: u32 = items_of(number, waits).await.iter().sum();
    total + tenfold(1, waits).await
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
fn kept_borrow<'w>(world: &'w [u32], waits: bool) -> u32 {
    let asked = tenfold(world[0], waits).await;
    asked + world[1]
}

/// Runs `$shape` on each input, with calls that end at once and with
/// calls that wait: both give the same value, and only those that wait
/// ask.
macro_rules! alike {
    ($($shape:ident: $inputs:expr),* $(,)?) => {{
        let kept = Kept::new();
        $(
            for number in $inputs {
                let (at_once, asked) = finished(&kept, drive(&kept, (), u64::MAX, |root| root.begin($shape(number, false))));
                assert!(asked.is_empty(), "nothing is asked where nothing waits");
                let (waited, _) = finished(&kept, drive(&kept, (), u64::MAX, |root| root.begin($shape(number, true))));
                assert_eq!(at_once, waited, "{} on {number}", stringify!($shape));
            }
        )*
    }};
}

#[test]
fn each_shape_gives_the_same_whether_its_calls_wait() {
    alike!(
        prefix: 0..4,
        two_awaits: 0..4,
        forward: 0..4,
        early_return: 0..8,
        if_value: 0..8,
        if_bound: 0..6,
        if_without_else: 0..5,
        nested_branches: 0..7,
        match_arms: 0..9,
        match_guard: 0..5,
        shadowing: 0..4,
        for_range: 0..8,
        for_slice: 0..4,
        while_loop: 0..9,
        loop_break: [0, 15, 40],
        tries: [0, 1, 5, 8, 9, 30],
        tail_try: [3, 95],
        option_try: [0, 1, 2, 3, 9],
        closures: 0..6,
        not_first: 0..7,
        unset: 0..3,
        borrow_before_wait: 0..3,
        branch_on_borrow: 0..4,
        short_circuit: 0..6,
        after_names: 0..3,
        autoref_borrow: 0..3,
    );
}

#[test]
fn the_other_shapes_run() {
    let kept = Kept::new();
    assert_eq!(
        finished(
            &kept,
            drive(&kept, (), u64::MAX, |root| root.begin(plain(4)))
        ),
        (5, vec![])
    );
    for waits in [false, true] {
        assert_eq!(
            finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root.begin(with_items(3, waits)))
            )
            .0,
            120
        );
        assert_eq!(
            finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root.begin(generic(3_u8, waits)))
            )
            .0,
            31
        );
        assert_eq!(
            finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root
                    .begin(Thing(2).method(waits)))
            )
            .0,
            22
        );
        assert_eq!(
            finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root
                    .begin(summed_items(3, waits)))
            )
            .0,
            43
        );
        let items = vec![1, 2, 3];
        assert_eq!(
            finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root
                    .begin(kept_borrow(&items, waits)))
            )
            .0,
            12
        );
    }
}

#[test]
fn a_recursion_deeper_than_the_native_frames_waits_for_the_driver() {
    let kept = Kept::new();
    for waits in [false, true] {
        let (value, asked) = finished(
            &kept,
            drive(&kept, (), u64::MAX, |root| root.begin(deep(500, waits))),
        );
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
    let Driven::Waits(verb, paused) =
        drive(&kept, (), u64::MAX, |root| root.begin(two_questions(4)))
    else {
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
    let Driven::Waits(_, paused) = drive(&kept, (), u64::MAX, |root| root.begin(two_questions(4)))
    else {
        panic!("the run waits on its first question")
    };
    for waits in [false, true] {
        let (value, _) = finished(
            &kept,
            drive(&kept, (), u64::MAX, |root| {
                root.begin(host(&kept, paused, waits))
            }),
        );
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
            finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root.begin(panics(1, waits))),
            )
        }));
        assert!(panicked.is_err());
        assert_eq!(
            finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root.begin(two_awaits(2, true)))
            ),
            (230, vec![2, 21])
        );
    }
}

/// The items of a list kept across waits: made before the first wait, grown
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
    total + slice + u32::try_from(list.len(run)).expect("a few items")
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
        list.push(run, asked + mine.get(run, 0));
    }
    mine.len(run) as u32
}

#[waits]
fn grown(count: u32, waits: bool) -> u32 {
    let list: Values<u32> = Values::of(run, &[1, 2, 3]);
    let made = grows(list, count, waits).await;
    let after: Values<u32> = Values::of(run, &[1000; 8]);
    let mut total = made;
    for index in 0..list.len(run) {
        total = total.wrapping_mul(3).wrapping_add(list.get(run, index));
    }
    total + after.get(run, 7)
}

/// A recursion that hands each level a list its caller made: the frames
/// of every level keep theirs while the bottom waits.
#[waits]
fn walked(depth: u32, below: Values<u32>, waits: bool) -> u32 {
    let mine: Values<u32> = Values::of(run, below.read(&run));
    mine.push(run, depth);
    if depth == 0 {
        let asked = tenfold(mine.len(run) as u32, waits).await;
        return asked + mine.read(&run).iter().sum::<u32>();
    }
    let deeper = walked(depth - 1, mine, waits).await;
    deeper + mine.get(run, mine.len(run) - 1)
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
        let (value, _) = finished(
            &kept,
            drive(&kept, (), u64::MAX, |root| root.begin(listed(3, waits))),
        );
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
            let (value, _) = finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root.begin(grown(count, waits))),
            );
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
            let (value, asked) = finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| root.begin(walk(depth, waits))),
            );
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
    let Driven::Waits(_, paused) = drive(&kept, (), u64::MAX, |root| {
        root.begin(listed_across_pause(2))
    }) else {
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
    let Driven::Waits(_, paused) = drive(&kept, (), u64::MAX, |root| {
        root.begin(listed_across_pause(2))
    }) else {
        panic!("the run waits on its first question")
    };
    for waits in [false, true] {
        let (value, _) = finished(
            &kept,
            drive(&kept, (), u64::MAX, |root| {
                root.begin(host_with_lists(&kept, paused, waits))
            }),
        );
        assert_eq!(value, 10 + (6 + 40 + 30) + 30);
        assert_eq!(lists_alive(), 0);
    }
}

/// A count kept in the run's state: each call adds its number before it
/// waits, and what it was answered after.
#[waits]
fn counted(number: u32, waits: bool) -> u32 {
    run.state(|count: &mut u32| *count += number);
    let asked = tenfold(number, waits).await;
    run.state(|count: &mut u32| *count += asked);
    asked
}

/// A run with a nested run of its own state between two counts.
#[waits]
fn counted_around<'k>(kept: &'k Kept, waits: bool) -> u32 {
    let first = counted(1, waits).await;
    let Driven::Done(inner, inner_count, _) = drive(kept, 100_u32, u64::MAX, |root| {
        root.begin(counted(2, false))
    }) else {
        panic!("a run that does not wait ends")
    };
    let second = counted(3, waits).await;
    first + inner + inner_count + second + run.state(|count: &mut u32| *count)
}

/// What a run with a count comes to, each verb replied to: its value and
/// its count.
fn counted_to<'kept, T>(kept: &'kept Kept, mut driven: Driven<'kept, T, u32>) -> (T, u32) {
    loop {
        match driven {
            Driven::Done(value, count, _) => return (value, count),
            Driven::Spent(_) => panic!("the tests give every run all the fuel"),
            Driven::Waits(verb, paused) => driven = take_up(kept, paused, replied(verb).1),
        }
    }
}

#[test]
fn a_run_reads_and_writes_its_state_and_keeps_it_where_it_waits() {
    let kept = Kept::new();
    assert_eq!(
        counted_to(
            &kept,
            drive(&kept, 5_u32, u64::MAX, |root| root.begin(counted(1, false)))
        ),
        (10, 16)
    );
    let Driven::Waits(_, paused) =
        drive(&kept, 5_u32, u64::MAX, |root| root.begin(counted(1, true)))
    else {
        panic!("the run waits on its question")
    };
    assert_eq!(paused.state(), 6, "the state is saved with the run");
    for _ in 0..2 {
        assert_eq!(
            counted_to(
                &kept,
                take_up(&kept, paused, Reply::Answer(Ok(10_u32.id())))
            ),
            (10, 16)
        );
    }
    for waits in [false, true] {
        let count = 1 + 10 + 3 + 30;
        assert_eq!(
            counted_to(
                &kept,
                drive(&kept, 0_u32, u64::MAX, |root| root
                    .begin(counted_around(&kept, waits)))
            ),
            (10 + 20 + 122 + 30 + count, count),
            "a nested run has its own state, and the run's is back after it"
        );
    }
}

/// A callee that changes a value its caller owns, across its own waits,
/// and owns one of its own, dropped when it ends.
#[waits]
fn appends(owned: Owned<Vec<u32>>, count: u32, waits: bool) -> u32 {
    let mine = Owned::new(run, vec![7_u32; 3]);
    for index in 0..count {
        let asked = tenfold(index, waits).await;
        owned.with(run, |items| items.push(asked));
        mine.with(run, |items| items.push(asked));
    }
    mine.with(run, |items| items.len() as u32)
}

#[waits]
fn appended(count: u32, waits: bool) -> u32 {
    let owned = Owned::new(run, vec![1_u32, 2]);
    let made = appends(owned, count, waits).await;
    let after = tenfold(1, waits).await;
    owned.with(run, |items| items.iter().sum::<u32>()) + made * 1000 + after
}

#[test]
fn an_owned_value_crosses_awaits_and_is_dropped_with_its_frame() {
    let kept = Kept::new();
    for waits in [false, true] {
        for count in [0, 1, 5] {
            let (value, asked) = finished(
                &kept,
                drive(&kept, (), u64::MAX, |root| {
                    root.begin(appended(count, waits))
                }),
            );
            let items: u32 = 3 + (0..count).map(|index| index * 10).sum::<u32>();
            assert_eq!(value, items + (3 + count) * 1000 + 10, "count {count}");
            assert_eq!(asked.len(), if waits { count as usize + 1 } else { 0 });
            assert_eq!(owned_alive(), 0, "the run's owned values are dropped");
        }
    }
}

/// An owned value changed before a pause and after it.
#[waits]
fn owned_across_pause(number: u32) -> u32 {
    let owned = Owned::new(run, vec![number]);
    let first = tenfold(number, true).await;
    owned.with(run, |items| items.push(first));
    let second = tenfold(number + 1, true).await;
    owned.with(run, |items| items.push(second));
    owned.get(run).iter().sum()
}

#[test]
fn each_copy_of_a_paused_run_owns_its_values() {
    let kept = Kept::new();
    let Driven::Waits(_, paused) = drive(&kept, (), u64::MAX, |root| {
        root.begin(owned_across_pause(2))
    }) else {
        panic!("the run waits on its first question")
    };
    assert_eq!(
        owned_alive(),
        0,
        "a pause leaves no owned value on the stacks"
    );
    for reply in [100, 7, 100] {
        let driven = take_up(&kept, paused, Reply::Answer(Ok(reply.id())));
        assert_eq!(finished(&kept, driven), (2 + reply + 30, vec![3]));
        assert_eq!(owned_alive(), 0);
    }
}

#[test]
#[should_panic(expected = "an owned value is lent once at a time")]
fn an_owned_value_is_lent_once_at_a_time() {
    #[waits]
    fn twice() -> u32 {
        let owned = Owned::new(run, vec![1_u32]);
        owned.with(run, |_| owned.with(run, |items| items.len() as u32))
    }
    let kept = Kept::new();
    let _ = drive(&kept, (), u64::MAX, |root| root.begin(twice()));
}

/// What the tests of the region read through: the region of their run,
/// as the checker's reader carries it.
#[derive(Clone, Copy)]
struct Reading<'run> {
    region: Region<'run>,
}

impl<'run> Reading<'run> {
    /// The squares of `0..count`, summed with the answers to each,
    /// kept across the waits as a frozen slice made from a `Vec`.
    #[waits]
    fn squares(self, count: u32) -> u32 {
        let frozen = {
            let squares: Vec<u32> = (0..count).map(|number| number * number).collect();
            self.region.freeze(&squares)
        };
        let mut sum = 0;
        for index in 0..frozen.len() {
            sum += ask(Tenfold(frozen[index])).await.unwrap_or(0) + frozen[index];
        }
        sum
    }

    /// `squares`, with one item dropped and two joined between the waits.
    #[waits]
    fn changed(self, count: u32) -> u32 {
        let mut list = self.region.freeze(&[1, 2, 3]);
        list = self.region.without(list, 1);
        let asked = ask(Tenfold(list[1])).await.unwrap_or(0);
        list = self.region.joined(list, &[asked]);
        let grown = self.region.with(list, 5);
        let again = self.squares(count).await;
        let grown_again = self.region.with(grown, 6);
        assert_eq!(
            (list.len(), grown, grown_again[..3] == *list),
            (3, &[1, 3, asked, 5][..], true)
        );
        grown_again.iter().sum::<u32>() - 11 + again
    }
}

#[test]
fn what_a_run_freezes_is_read_where_it_waits_and_by_each_copy() {
    let kept = Kept::new();
    let expected = |count: u32| (0..count).map(|number| number * number * 11).sum::<u32>();
    let driven = drive(&kept, (), u64::MAX, |root| {
        let region = root.region();
        root.begin(Reading { region }.squares(5))
    });
    assert_eq!(finished(&kept, driven), (expected(5), vec![0, 1, 4, 9, 16]));
    let Driven::Waits(_, paused) = drive(&kept, (), u64::MAX, |root| {
        let region = root.region();
        root.begin(Reading { region }.changed(4))
    }) else {
        panic!("the run waits on its first question")
    };
    for reply in [30, 7, 30] {
        let driven = take_up(&kept, paused, Reply::Answer(Ok(reply.id())));
        assert_eq!(
            finished(&kept, driven),
            (1 + 3 + reply + expected(4), vec![0, 1, 4, 9])
        );
    }
    let measure = region_measure();
    assert!(
        measure.kept_bytes > 0,
        "a paused run's region is in its kept"
    );
}

#[test]
fn a_run_past_its_fuel_is_ended() {
    #[waits]
    fn deep(depth: u32) -> u32 {
        if depth == 0 {
            0
        } else {
            deep(depth - 1).await + 1
        }
    }
    let kept = Kept::new();
    assert!(matches!(
        drive(&kept, (), 10, |root| root.begin(deep(10))),
        Driven::Spent(())
    ));
    let Driven::Done(value, (), left) = drive(&kept, (), 15, |root| root.begin(deep(10))) else {
        panic!("the run ends within its fuel")
    };
    assert_eq!((value, left), (10, 4));
}

impl<'run> Reading<'run> {
    /// The sum of what it froze before and after a nested run of its
    /// own, which froze in a region of its own.
    #[waits]
    fn hosts(self, count: u32) -> u32 {
        let outer = self.region.freeze(&[count, count + 1]);
        let kept = Kept::new();
        let inner = match drive(&kept, (), u64::MAX, |root| {
            let region = root.region();
            root.begin(Reading { region }.squares(count))
        }) {
            Driven::Done(value, (), _) => value,
            _ => panic!("the nested run waits on nothing"),
        };
        let more = self.region.freeze(&[inner]);
        outer[0] + outer[1] + more[0]
    }
}

#[test]
fn a_nested_run_freezes_in_a_region_of_its_own() {
    let kept = Kept::new();
    let driven = drive(&kept, (), u64::MAX, |root| {
        let region = root.region();
        root.begin(Reading { region }.hosts(0))
    });
    assert_eq!(finished(&kept, driven), (1, vec![]));
}
