//! Each kind of change of the paths, made past a mark and undone: the
//! state is then the one the mark found (`PathsUndo`). Unmarked, a
//! change keeps nothing.
//!
//! Time: O(the changes made, and the state, for each comparison).
//! Space: the state, as text, twice.

use super::{At, Binder, Computing, Frame, Paths};
use crate::here::{Positions, Standing};
use crate::log::{Computes, Framed};
use crate::paths::skeleton::Step;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_conversion::class::Held;
use luminus_structures::Stacks;
use luminus_terms::{Kind, Kinded};
use luminus_values::evaluate::State;
use luminus_values::levels::Found;
use luminus_values::limits::Bounds;
use luminus_values::value::{Local, Region, Value};

fn type_() -> Value {
    Value::sort_at(None, Found::LOWEST)
}

fn locals(count: usize) -> Vec<Local> {
    let bounds = Bounds::new(
        (1 << 16, 1 << 20, 1 << 24),
        Stacks::default(),
        (1 << 16, 1 << 8),
    );
    let mut state = State::new(Region::new(), bounds);
    (0..count).map(|_| state.values().local(type_())).collect()
}

/// Makes `change` past a mark, checks that it changed the state, goes
/// back, and checks that the state is the one before.
#[track_caller]
fn paths_undone(paths: &mut Paths, change: impl FnOnce(&mut Paths)) {
    let before = paths.state();
    let mark = paths.mark();
    change(paths);
    assert_ne!(paths.state(), before, "the change changes the paths");
    paths.back(mark);
    assert_eq!(paths.state(), before);
}

fn binder(local: Local, ends: bool) -> Binder {
    Binder {
        local,
        held: Held::Linear,
        ends,
        depth: 0,
        place: Spot(1),
        event: 0,
    }
}

fn computing() -> Computing {
    Computing {
        event: 4,
        first: 0,
        type_: type_(),
        computes: Computes::Always,
    }
}

fn held() -> Standing {
    Standing::Held {
        type_: type_(),
        mark: None,
        inside: Held::Linear,
    }
}

#[test]
fn each_change_of_the_paths_is_undone() {
    let locals = locals(3);
    let mut paths = Paths::new();
    // Unmarked, each change stands and keeps nothing.
    paths.begins(0);
    paths.change_positions(|positions| positions.enter(held()));
    paths.enter(Some(At::Result), 1, true);
    paths_undone(&mut paths, |paths| paths.stand_at(3));
    paths_undone(&mut paths, |paths| paths.begins(2));
    paths_undone(&mut paths, |paths| paths.begins(0));
    paths_undone(&mut paths, |paths| {
        paths.change_positions(Positions::enter_erased);
        paths.enter(None, 2, true);
    });
    paths_undone(&mut paths, |paths| {
        paths.leave();
    });
    paths_undone(&mut paths, |paths| paths.front_begins(0).unwrap());
    paths.front_begins(0).unwrap();
    paths_undone(&mut paths, |paths| paths.front_ends().unwrap());
    paths.front_ends().unwrap();
    paths_undone(&mut paths, |paths| {
        paths.change_positions(Positions::set_aside);
    });
    paths_undone(&mut paths, |paths| {
        let aside = paths.change_positions(Positions::set_aside);
        paths.change_positions(Positions::enter_erased);
        paths.change_positions(|positions| positions.enter_again(aside));
    });
    paths_undone(&mut paths, |paths| {
        paths.change_positions(Positions::enter_erased);
        paths.change_positions(|positions| positions.function_begins(Kinded::Is(Kind::Tracked)));
    });
    paths.change_positions(|positions| positions.function_begins(Kinded::Is(Kind::Checked)));
    paths_undone(&mut paths, |paths| {
        paths.change_positions(Positions::function_ends)
    });
    paths.change_positions(Positions::function_ends);
    paths_undone(&mut paths, |paths| {
        paths.bind(binder(locals[0], true), true)
    });
    paths.bind(binder(locals[0], false), false);
    paths_undone(&mut paths, |paths| {
        paths.bind(binder(locals[0], false), false)
    });
    paths.bind(binder(locals[1], true), true);
    paths_undone(&mut paths, Paths::excused);
    let frame = Frame {
        framed: Framed::Function,
        constant: None,
        beside: None,
    };
    paths_undone(&mut paths, |paths| paths.function_begins(frame, true));
    paths.function_begins(frame, true);
    paths_undone(&mut paths, |paths| {
        paths.function_ends().unwrap();
    });
    paths_undone(&mut paths, Paths::match_begins);
    paths_undone(&mut paths, |paths| paths.takes_apart(locals[2]));
    paths.takes_apart(locals[2]);
    paths.match_begins();
    paths_undone(&mut paths, |paths| {
        paths.match_ends().unwrap();
    });
    let steps = [
        Step::Function,
        Step::Branches,
        Step::Ended,
        Step::Branch,
        Step::BranchEnd,
        Step::BranchesEnd,
        Step::FunctionEnd,
    ];
    for step in steps {
        paths_undone(&mut paths, |paths| {
            paths.reach_step(step);
        });
        paths.reach_step(step);
    }
    paths_undone(&mut paths, |paths| paths.never_ends(locals[2]));
    paths_undone(&mut paths, |paths| {
        paths.set_constant(Some(computing()));
    });
    paths_undone(&mut paths, |paths| {
        paths.hold_subject(5, (Held::Free, Held::Free))
    });
    paths.hold_subject(5, (Held::Free, Held::Free));
    paths_undone(&mut paths, |paths| {
        paths.hold_subject(5, (Held::Ghost, Held::Ghost))
    });
    paths.enter(
        Some(At::Project {
            whole: type_(),
            field: 0,
            type_: type_(),
            mark: None,
            named: false,
        }),
        6,
        false,
    );
    let top = paths.entered.len() - 1;
    paths_undone(&mut paths, |paths| paths.name_projected(top));
    // Every change at once, under one mark.
    let changes = |paths: &mut Paths| {
        paths.stand_at(9);
        paths.begins(9);
        paths.front_begins(9).unwrap();
        paths.bind(binder(locals[2], true), true);
        paths.excused();
        paths.function_begins(frame, true);
        paths.match_begins();
        paths.branch_begins(None).unwrap();
        paths.takes_apart(locals[0]);
        paths.match_ends().unwrap();
        paths.function_ends().unwrap();
        paths.front_ends().unwrap();
        paths.name_projected(top);
        paths.leave();
        paths.never_ends(locals[1]);
        paths.set_constant(Some(computing()));
        paths.hold_subject(7, (Held::Linear, Held::Linear));
    };
    paths_undone(&mut paths, changes);
}
