//! Each kind of change of the uses, made past a mark and undone: the
//! state is then the one the mark found (`UsesUndo`).
//!
//! Time: O(the changes made, and the state, for each comparison).
//! Space: the state, as text, twice.

use super::super::{Analysis, Paths};
use super::Uses;
use luminus_rules_block_in_work::run::Spot;

/// Makes `change` past a mark, checks that it changed the state, goes
/// back, and checks that the state is the one before.
#[track_caller]
fn uses_undone(uses: &mut Uses, change: impl FnOnce(&mut Uses)) {
    let before = uses.state();
    let mark = uses.mark();
    change(uses);
    assert_ne!(uses.state(), before, "the change changes the uses");
    uses.back(mark);
    assert_eq!(uses.state(), before);
}

#[test]
fn each_change_of_the_uses_is_undone() {
    let paths = Paths::new();
    let mut uses = Uses::new();
    uses.bind(0, None);
    let whole = uses.slot(0);
    uses_undone(&mut uses, |uses| uses.bind(1, None));
    uses_undone(&mut uses, |uses| uses.bind(1, Some((whole, 2))));
    uses.bind(1, Some((whole, 2)));
    let field = uses.slot(1);
    uses_undone(&mut uses, |uses| {
        uses.tick();
    });
    uses_undone(&mut uses, |uses| uses.fill(field, Some(Spot(3)), 3));
    uses.fill(whole, Some(Spot(4)), 4);
    uses_undone(&mut uses, |uses| {
        uses.empty(whole);
    });
    uses_undone(&mut uses, |uses| uses.filled(whole));
    uses.filled(whole);
    uses.filled(field);
    uses_undone(&mut uses, |uses| uses.unfill(0));
    uses_undone(&mut uses, |uses| {
        uses.split_filled(0);
    });
    uses_undone(&mut uses, |uses| {
        uses.close_bound(0);
    });
    uses_undone(&mut uses, |uses| uses.takes(5, whole));
    uses.takes(5, whole);
    uses_undone(&mut uses, |uses| uses.takes(5, field));
    uses_undone(&mut uses, |uses| uses.opens(6, field));
    uses_undone(&mut uses, |uses| uses.function_begins(&paths));
    uses.function_begins(&paths);
    uses_undone(&mut uses, |uses| {
        uses.function_closes().unwrap();
    });
    uses_undone(&mut uses, |uses| uses.branches_begin(&paths, &[], 0));
    uses.branches_begin(&paths, &[], 0);
    uses_undone(&mut uses, |uses| uses.touched(whole, (1, 1, None, 0, 0)));
    uses_undone(&mut uses, |uses| uses.first_end(Spot(7)));
    uses_undone(&mut uses, |uses| {
        uses.give_back(Some((whole, Spot(8)))).unwrap();
    });
    uses.touched(whole, (1, 1, None, 0, 0));
    uses_undone(&mut uses, |uses| uses.branches_end(&paths, 1));
    uses_undone(&mut uses, |uses| uses.branches_end(&paths, 0));
    // Every change at once, under one mark.
    uses_undone(&mut uses, |uses| {
        uses.bind(2, None);
        uses.bind(3, Some((field, 1)));
        uses.fill(field, Some(Spot(9)), 9);
        uses.filled(field);
        uses.takes(10, field);
        uses.opens(11, whole);
        uses.function_begins(&paths);
        uses.branches_begin(&paths, &[], 0);
        uses.touched(field, (2, 1, None, 0, 0));
        uses.first_end(Spot(12));
        uses.give_back(Some((field, Spot(13)))).unwrap();
        uses.give_back(None).unwrap();
        uses.branches_end(&paths, 1);
        uses.unfill(0);
        uses.split_filled(0);
        uses.function_closes().unwrap();
        uses.close_bound(0);
        uses.branches_end(&paths, 1);
    });
}
