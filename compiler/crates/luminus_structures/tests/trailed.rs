//! A map whose changes a checkpoint takes back, through its public
//! interface.

use luminus_structures::{Part, TrailedMap};

/// What each key holds, in key order.
fn held(map: &TrailedMap<u32, u32>, keys: &[u32]) -> Vec<Option<u32>> {
    keys.iter().map(|key| map.get(key).copied()).collect()
}

#[test]
fn a_rollback_gives_back_what_the_map_held_at_its_mark() {
    let mut map = TrailedMap::new();
    map.insert(1, 10);
    let outer = map.mark();
    map.insert(1, 11);
    map.insert(2, 20);
    let inner = map.mark();
    map.remove(&1);
    map.insert(3, 30);
    map.back(inner);
    assert_eq!(held(&map, &[1, 2, 3]), [Some(11), Some(20), None]);
    map.back(outer);
    assert_eq!(held(&map, &[1, 2, 3]), [Some(10), None, None]);
}

#[test]
fn a_commit_keeps_what_an_outer_rollback_still_takes_back() {
    let mut map = TrailedMap::new();
    let outer = map.mark();
    let inner = map.mark();
    map.insert(1, 10);
    map.keep(inner);
    assert_eq!(held(&map, &[1]), [Some(10)]);
    map.back(outer);
    assert_eq!(held(&map, &[1]), [None]);
    // With no mark open nothing is trailed, and a change stays.
    map.insert(2, 20);
    let mark = map.mark();
    map.back(mark);
    assert_eq!(held(&map, &[2]), [Some(20)]);
}
