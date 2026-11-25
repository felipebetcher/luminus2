//! `#[waits]` and the run it runs in: each shape of a body gives the same
//! value whether the calls it awaits end at once or wait, and asks only
//! where they wait; and a paused run is taken up anywhere, as often as it
//! is copied.

#![feature(coroutines, coroutine_clone)]

use luminus_rules::engine::{ValueId, parts_of};
use luminus_rules::{
    Chain, Datum, Driven, Erased, FrozenArray, FrozenList, FrozenMap, Fuel, Kept, Paused, Question,
    Refusal, Region, Reply, Verb, ask, drive, region_in_use, region_measure, take_up, waits,
};

/// The question the tests wait on: its answer is ten times its number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct Tenfold(u32);

impl Question for Tenfold {
    type Answer = u32;
}

/// The word of `number`, as the engine answers with it.
fn word(number: u32) -> ValueId {
    parts_of(Erased::of(number)).1
}

/// The number a verb asks of, and the engine's reply to it.
fn replied(verb: Verb) -> (u32, Reply) {
    let Verb::Ask(asked) = verb else {
        panic!("the tests ask and do nothing else: {verb:?}")
    };
    let Tenfold(number) = asked.read().expect("the tests ask `Tenfold`");
    (number, Reply::Answer(Ok(word(number * 10))))
}

/// What `driven` comes to, each verb replied to: its value, and the
/// numbers asked of, in order.
fn finished<T>(mut driven: Driven<'_, T>) -> (T, Vec<u32>) {
    let mut asked = Vec::new();
    loop {
        match driven {
            Driven::Done(value, (), _) => return (value, asked),
            Driven::Waits(verb, paused) => {
                let (number, reply) = replied(verb);
                asked.push(number);
                driven = take_up(paused, reply);
            }
            Driven::Spent(()) | Driven::Unlent(()) => {
                panic!("the tests give every run all the fuel, and read no content unlent")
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
            $(
            for number in $inputs {
                let (at_once, asked) = finished(drive((), Fuel::calls(u64::MAX), |root| root.begin($shape(number, false))));
                assert!(asked.is_empty(), "nothing is asked where nothing waits");
                let (waited, _) = finished(drive((), Fuel::calls(u64::MAX), |root| root.begin($shape(number, true))));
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
    assert_eq!(
        finished(drive((), Fuel::calls(u64::MAX), |root| root.begin(plain(4)))),
        (5, vec![])
    );
    for waits in [false, true] {
        assert_eq!(
            finished(drive((), Fuel::calls(u64::MAX), |root| root
                .begin(with_items(3, waits))))
            .0,
            120
        );
        assert_eq!(
            finished(drive((), Fuel::calls(u64::MAX), |root| root
                .begin(generic(3_u8, waits))))
            .0,
            31
        );
        assert_eq!(
            finished(drive((), Fuel::calls(u64::MAX), |root| root
                .begin(Thing(2).method(waits))))
            .0,
            22
        );
        assert_eq!(
            finished(drive((), Fuel::calls(u64::MAX), |root| root
                .begin(summed_items(3, waits))))
            .0,
            43
        );
        let items = vec![1, 2, 3];
        assert_eq!(
            finished(drive((), Fuel::calls(u64::MAX), |root| root
                .begin(kept_borrow(&items, waits))))
            .0,
            12
        );
    }
}

#[test]
fn a_recursion_deeper_than_the_native_frames_waits_for_the_driver() {
    for waits in [false, true] {
        let (value, asked) = finished(drive((), Fuel::calls(u64::MAX), |root| {
            root.begin(deep(500, waits))
        }));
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
    let Driven::Waits(verb, paused) = drive((), Fuel::calls(u64::MAX), |root| {
        root.begin(two_questions(4))
    }) else {
        panic!("the run waits on its first question")
    };
    assert_eq!(replied(verb).0, 4);
    let copy = paused.clone();
    let ended = |paused: Paused<'_, u32>, reply: u32| {
        let driven = take_up(paused.clone(), Reply::Answer(Ok(word(reply))));
        finished(driven)
    };
    assert_eq!(ended(copy.clone(), 7), (7050, vec![5]));
    assert_eq!(ended(paused, 9), (9050, vec![5]));
    assert_eq!(ended(copy, 7), (7050, vec![5]));
}

/// The rest of a paused run, taken up from inside another run, where the
/// stacks stand higher.
#[waits]
fn host<'k>(paused: &'k Paused<'k, u32>, waits: bool) -> u32 {
    let asked = tenfold(1, waits).await;
    let inner = finished(take_up(paused.clone(), Reply::Answer(Ok(word(70))))).0;
    asked + inner
}

#[test]
fn a_paused_run_is_taken_up_where_the_stacks_stand_higher() {
    let Driven::Waits(_, paused) = drive((), Fuel::calls(u64::MAX), |root| {
        root.begin(two_questions(4))
    }) else {
        panic!("the run waits on its first question")
    };
    for waits in [false, true] {
        let (value, _) = finished(drive((), Fuel::calls(u64::MAX), |root| {
            root.begin(host(&paused, waits))
        }));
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
    for waits in [false, true] {
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            finished(drive((), Fuel::calls(u64::MAX), |root| {
                root.begin(panics(1, waits))
            }))
        }));
        assert!(panicked.is_err());
        assert_eq!(
            finished(drive((), Fuel::calls(u64::MAX), |root| root
                .begin(two_awaits(2, true)))),
            (230, vec![2, 21])
        );
    }
}

/// What the tests of the state read through: the region of their run,
/// which gives the state.
#[derive(Clone, Copy)]
struct Counting<'run> {
    region: Region<'run>,
}

impl<'run> Counting<'run> {
    /// A count kept in the run's state: each call adds its number before
    /// it waits, and what it was answered after.
    #[waits]
    fn counted(self, number: u32, waits: bool) -> u32 {
        self.region.state(|count: &mut u32| *count += number);
        let asked = tenfold(number, waits).await;
        self.region.state(|count: &mut u32| *count += asked);
        asked
    }

    /// A run with a nested run of its own state between two counts.
    #[waits]
    fn counted_around(self, waits: bool) -> u32 {
        let first = self.counted(1, waits).await;
        let Driven::Done(inner, inner_count, _) = drive(100_u32, Fuel::calls(u64::MAX), |root| {
            let region = root.region();
            root.begin(Counting { region }.counted(2, false))
        }) else {
            panic!("a run that does not wait ends")
        };
        let second = self.counted(3, waits).await;
        first + inner + inner_count + second + self.region.state(|count: &mut u32| *count)
    }
}

/// What a run with a count comes to, each verb replied to: its value and
/// its count.
fn counted_to<T>(mut driven: Driven<'_, T, u32>) -> (T, u32) {
    loop {
        match driven {
            Driven::Done(value, count, _) => return (value, count),
            Driven::Spent(_) | Driven::Unlent(_) => {
                panic!("the tests give every run all the fuel, and read no content unlent")
            }
            Driven::Waits(verb, paused) => driven = take_up(paused, replied(verb).1),
        }
    }
}

#[test]
fn a_run_reads_and_writes_its_state_and_keeps_it_where_it_waits() {
    assert_eq!(
        counted_to(drive(5_u32, Fuel::calls(u64::MAX), |root| {
            let region = root.region();
            root.begin(Counting { region }.counted(1, false))
        })),
        (10, 16)
    );
    let Driven::Waits(_, paused) = drive(5_u32, Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Counting { region }.counted(1, true))
    }) else {
        panic!("the run waits on its question")
    };
    assert_eq!(paused.state(), 6, "the state is saved with the run");
    for _ in 0..2 {
        assert_eq!(
            counted_to(take_up(paused.clone(), Reply::Answer(Ok(word(10))))),
            (10, 16)
        );
    }
    for waits in [false, true] {
        let count = 1 + 10 + 3 + 30;
        assert_eq!(
            counted_to(drive(0_u32, Fuel::calls(u64::MAX), |root| {
                let region = root.region();
                root.begin(Counting { region }.counted_around(waits))
            })),
            (10 + 20 + 122 + 30 + count, count),
            "a nested run has its own state, and the run's is back after it"
        );
    }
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
    let expected = |count: u32| (0..count).map(|number| number * number * 11).sum::<u32>();
    let driven = drive((), Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.squares(5))
    });
    assert_eq!(finished(driven), (expected(5), vec![0, 1, 4, 9, 16]));
    let Driven::Waits(_, paused) = drive((), Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.changed(4))
    }) else {
        panic!("the run waits on its first question")
    };
    for reply in [30, 7, 30] {
        let driven = take_up(paused.clone(), Reply::Answer(Ok(word(reply))));
        assert_eq!(
            finished(driven),
            (1 + 3 + reply + expected(4), vec![0, 1, 4, 9])
        );
    }
}

/// What a function no caller hands a region reads of its world and
/// freezes in the region of its run.
#[waits]
fn begun<'w>(world: &'w [u32], count: u32) -> u32 {
    let region = luminus_rules::region().await;
    let squares = Reading { region }.squares(count).await;
    squares + world[0]
}

/// A call made before its run, the run's lifetime unknown where it is
/// made: what an engine that lists the function begins.
fn begin_made<
    'w,
    C: luminus_rules::Begins<'w, Output = u32> + luminus_rules::HoldsNoRegion + 'w,
>(
    world: &'w [u32],
    make: impl Fn(&'w [u32]) -> C,
) -> (u32, Vec<u32>) {
    let call = make(world);
    finished(drive((), Fuel::calls(u64::MAX), move |root| {
        call.begin(root)
    }))
}

#[test]
fn a_call_made_before_its_run_begins_in_it_and_freezes_in_its_region() {
    let world = [7];
    let (value, asked) = begin_made(&world, |world| begun(world, 3));
    let squares = (0..3).map(|number| number * number * 11).sum::<u32>();
    assert_eq!((value, asked), (squares + 7, vec![0, 1, 4]));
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
    assert!(matches!(
        drive((), Fuel::calls(10), |root| root.begin(deep(10))),
        Driven::Spent(())
    ));
    let Driven::Done(value, (), left) = drive((), Fuel::calls(15), |root| root.begin(deep(10)))
    else {
        panic!("the run ends within its fuel")
    };
    assert_eq!((value, left), (10, 4));
}

/// A run whose fuel its work alone spends spends none on the calls it
/// begins, however deep, and is spent by its work past its fuel.
#[test]
fn a_run_of_work_spends_its_work_alone() {
    #[waits]
    fn deep(depth: u32) -> u32 {
        if depth == 0 {
            0
        } else {
            deep(depth - 1).await + 1
        }
    }
    #[waits]
    fn worked(steps: u64) -> u32 {
        let _ = luminus_rules::region().await.spend(steps);
        deep(100).await
    }
    let work = |left| Fuel {
        left,
        spends: luminus_rules::Spends::Work,
    };
    let Driven::Done(value, (), left) = drive((), work(10), |root| root.begin(worked(6))) else {
        panic!("the calls spend nothing")
    };
    assert_eq!((value, left), (100, 4));
    assert!(matches!(
        drive((), work(5), |root| root.begin(worked(6))),
        Driven::Spent(())
    ));
}

impl<'run> Reading<'run> {
    /// The sum of what it froze before and after a nested run of its
    /// own, which froze in a region of its own.
    #[waits]
    fn hosts(self, count: u32) -> u32 {
        let outer = self.region.freeze(&[count, count + 1]);
        let inner = match drive((), Fuel::calls(u64::MAX), |root| {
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
    let driven = drive((), Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.hosts(0))
    });
    assert_eq!(finished(driven), (1, vec![]));
}

impl<'run> Reading<'run> {
    /// A map and a list grown across waits, each version read after:
    /// the map of `0..count` to its tenfold, as answered, and the list of
    /// the answers, the first set to the count.
    #[waits]
    fn grown_frozen(self, count: u32) -> u32 {
        let mut map = FrozenMap::new();
        let mut list = FrozenList::new();
        let mut versions: Chain<'run, FrozenMap<'run, u32, u32>> = Chain::EMPTY;
        for number in 0..count {
            let answer = ask(Tenfold(number)).await.unwrap_or(0);
            versions = versions.with(self.region, map);
            map = map.insert(self.region, number, answer);
            list = list.push(self.region, answer);
        }
        // Every version holds the keys inserted before it, and no other.
        for (made, version) in versions.last_first().enumerate() {
            let length = count as usize - 1 - made;
            assert_eq!(version.len(), length);
            for number in 0..count {
                let held = version.get(&number);
                assert_eq!(held, (number < length as u32).then_some(number * 10));
            }
        }
        map = map.insert(self.region, 3, 0);
        list = list.set(self.region, 0, count);
        assert_eq!(
            (map.len(), map.get(&3), list.get(count as usize)),
            (count as usize, Some(0), None)
        );
        list.iter().sum::<u32>() + map.get(&(count - 1)).unwrap_or(0)
    }
}

#[test]
fn a_frozen_map_and_list_keep_every_version() {
    let count = 200;
    let expected = (1..count).map(|number| number * 10).sum::<u32>() + count + (count - 1) * 10;
    let driven = drive((), Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.grown_frozen(count))
    });
    assert_eq!(finished(driven).0, expected);
}

impl<'run> Reading<'run> {
    /// Two arrays grown in turn across waits, and an older version of
    /// one grown apart: each reads what was pushed to it.
    #[waits]
    fn arrays_in_turn(self, count: u32) -> u32 {
        let mut answers = FrozenArray::new();
        let mut numbers = FrozenArray::new();
        let mut older = FrozenArray::new();
        for number in 0..count {
            let answer = ask(Tenfold(number)).await.unwrap_or(0);
            answers = answers.push(self.region, answer);
            numbers = numbers.push(self.region, number);
            if number == count / 2 {
                older = numbers;
            }
        }
        let apart = older.push(self.region, 7);
        let grown = numbers.push(self.region, 8);
        assert_eq!(apart.len(), count as usize / 2 + 2);
        assert_eq!(
            (
                apart[apart.len() - 1],
                apart[..apart.len() - 1] == numbers.read()[..apart.len() - 1]
            ),
            (7, true)
        );
        assert_eq!((grown[count as usize], numbers.len()), (8, count as usize));
        assert!(
            answers
                .read()
                .iter()
                .copied()
                .eq((0..count).map(|number| number * 10))
        );
        answers.read().iter().sum::<u32>() + numbers.read().iter().sum::<u32>()
    }
}

#[test]
fn arrays_grown_in_turn_keep_their_items() {
    let count = 100;
    let driven = drive((), Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.arrays_in_turn(count))
    });
    assert_eq!(finished(driven).0, (0..count).sum::<u32>() * 11);
}

std::thread_local! {
    /// The values owned by runs of this thread that were dropped.
    static DROPPED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A value a run owns, which counts its drop.
struct Counted(u32);

impl Drop for Counted {
    fn drop(&mut self) {
        DROPPED.with(|dropped| dropped.set(dropped.get() + 1));
    }
}

fn dropped() -> usize {
    DROPPED.with(std::cell::Cell::get)
}

impl<'run> Reading<'run> {
    /// The sum of `count` items it freezes and of a value it owns, with
    /// a wait between: a result that holds no borrow, so the call gives
    /// back what it froze.
    #[waits]
    fn frozen_sum(self, count: u32, waits: bool) -> u32 {
        let items = self.region.freeze_each(0..count);
        let owned = self.region.own(Counted(count));
        let asked = tenfold(count, waits).await;
        items.iter().sum::<u32>() + owned.0 + asked
    }

    /// `count` items frozen and given back: a result that holds a borrow,
    /// so nothing is given back.
    #[waits]
    fn frozen_items(self, count: u32, waits: bool) -> &'run [u32] {
        let items = self.region.freeze_each(0..count);
        let _ = tenfold(count, waits).await;
        items
    }

    /// A callee that extends its caller's slice in place, and gives it
    /// back with the rest of what it froze.
    #[waits]
    fn extends(self, items: &'run [u32], waits: bool) -> u32 {
        let longer = self.region.with(items, 99);
        let _ = tenfold(1, waits).await;
        longer.iter().sum()
    }

    /// Calls that give back and one that does not, each read after: what
    /// the caller holds is below every mark given back.
    #[waits]
    fn gives_back(self, waits: bool) -> u32 {
        let mine = self.region.freeze(&[1, 2, 3]);
        let before = region_in_use();
        let mut total = 0;
        for count in 1..20 {
            total += self.frozen_sum(count, waits).await;
            if !waits {
                assert_eq!(
                    region_in_use(),
                    before,
                    "a call that gives back leaves the region as it was"
                );
            }
        }
        let kept = self.frozen_items(5, waits).await;
        let extended = self.extends(mine, waits).await;
        let grown = self.region.with(mine, 4);
        let more = self.frozen_sum(30, waits).await;
        assert_eq!(
            (mine, kept, grown),
            (&[1, 2, 3][..], &[0, 1, 2, 3, 4][..], &[1, 2, 3, 4][..])
        );
        total + kept.iter().sum::<u32>() + extended + more
    }
}

#[test]
fn a_call_whose_result_holds_no_borrow_gives_back_what_it_froze() {
    let expected = |count: u32| (0..count).sum::<u32>() + count + count * 10;
    let total = (1..20).map(expected).sum::<u32>() + 10 + 105 + expected(30);
    for waits in [false, true] {
        let before = dropped();
        let driven = drive((), Fuel::calls(u64::MAX), |root| {
            let region = root.region();
            root.begin(Reading { region }.gives_back(waits))
        });
        assert_eq!(finished(driven).0, total);
        assert_eq!(dropped() - before, 20, "each owned value is dropped once");
    }
}

#[test]
fn a_paused_run_and_its_copies_drop_what_they_own_once() {
    let before = dropped();
    let Driven::Waits(_, paused) = drive((), Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.frozen_sum(3, true))
    }) else {
        panic!("the run waits on its question")
    };
    for reply in [30, 7] {
        let driven = take_up(paused.clone(), Reply::Answer(Ok(word(reply))));
        assert_eq!(finished(driven).0, 3 + 3 + reply);
    }
    assert_eq!(dropped(), before, "the paused run holds its value");
    drop(paused);
    assert_eq!(dropped() - before, 1);
}

impl<'run> Reading<'run> {
    /// An array grown before a pause and after it: each copy taken up
    /// pushes to the array whose room it shares with the run.
    #[waits]
    fn array_across_pause(self) -> u32 {
        let mut items = FrozenArray::new();
        for number in 0..3 {
            items = items.push(self.region, number);
        }
        let asked = ask(Tenfold(1)).await.unwrap_or(0);
        let after = items.push(self.region, asked);
        let again = after.push(self.region, 5);
        assert_eq!(after.read(), &[0, 1, 2, asked]);
        assert_eq!(again.read(), &[0, 1, 2, asked, 5]);
        again.iter().sum()
    }
}

#[test]
fn each_copy_of_a_paused_run_pushes_to_its_array_alone() {
    let Driven::Waits(_, paused) = drive((), Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.array_across_pause())
    }) else {
        panic!("the run waits on its question")
    };
    for reply in [30, 7, 30] {
        let driven = take_up(paused.clone(), Reply::Answer(Ok(word(reply))));
        assert_eq!(finished(driven).0, 3 + reply + 5);
    }
}

impl<'run> Reading<'run> {
    /// A call that freezes a kilobyte and waits before it ends: what it
    /// froze is given back where it ends, after its run was taken up.
    #[waits]
    fn frozen_across_a_wait(self, number: u32) -> u32 {
        let items = self.region.freeze(&[number; 256]);
        let asked = ask(Tenfold(number)).await.unwrap_or(0);
        items[255] + asked
    }

    /// `count` such calls in turn.
    #[waits]
    fn waits_in_turn(self, count: u32) -> u32 {
        let mut total = 0;
        for number in 0..count {
            total += self.frozen_across_a_wait(number).await;
        }
        total
    }
}

#[test]
fn a_run_that_waits_again_and_again_holds_what_its_calls_in_progress_froze() {
    let _ = region_measure();
    let count = 1000;
    let driven = drive((), Fuel::calls(u64::MAX), |root| {
        let region = root.region();
        root.begin(Reading { region }.waits_in_turn(count))
    });
    assert_eq!(
        finished(driven).0,
        (0..count).map(|number| number * 11).sum::<u32>()
    );
    let held = region_measure().most_held;
    assert!(
        held <= 4096,
        "the chunks held at once, {held} bytes, follow one call's kilobyte, not the {count} pauses"
    );
}

/// A reader of content, as the engine lends one: each set read in order
/// is the array it holds.
struct Lends {
    sorted: u64,
}

impl luminus_rules::engine::Content for Lends {
    fn description(&self, _: luminus_rules::Hole) -> Erased {
        unreachable!("the tests read no description")
    }

    fn in_order(&self, _: luminus_rules::engine::InOrder) -> u64 {
        self.sorted
    }
}

/// The first item of a set read in order, then a question.
#[waits]
fn sorted_then_asked<'k>(kept: &'k Kept, waits: bool) -> u32 {
    let set = luminus_structures::InternedSet::<u32>::of_root(None);
    let items = luminus_rules::in_order(set).await;
    items.read(kept)[0] + tenfold(1, waits).await
}

#[test]
fn a_read_of_content_is_a_call_where_a_reader_is_lent_and_ends_the_run_where_none_is() {
    let kept = Kept::new();
    #[expect(
        clippy::disallowed_methods,
        reason = "the test lends the array the engine's reader would"
    )]
    let lends = Lends {
        sorted: luminus_rules::Array::of([4_u32, 9], &kept).word(),
    };
    for waits in [false, true] {
        let (value, asked) = luminus_rules::engine::reading(&lends, || {
            finished(drive((), Fuel::calls(u64::MAX), |root| {
                root.begin(sorted_then_asked(&kept, waits))
            }))
        });
        assert_eq!(
            (value, asked.len()),
            (4 + 10, usize::from(waits)),
            "the read waits on nothing"
        );
    }
    assert!(matches!(
        drive((), Fuel::calls(u64::MAX), |root| root
            .begin(sorted_then_asked(&kept, false))),
        Driven::Unlent(())
    ));
}
