//! Where the walk stands (`WalkPosition`): the positions entered around
//! what is typed now (`here.rs`), the spot a fault the walk logs blames,
//! the body of `main` the walk is in, and the innermost lambda open. A
//! walk taken up later stands where it stood (`stood`, `resume`) and the
//! walk stands again where it was once that one ends (`resumed`). The
//! replay stands in positions of its own (`replay.rs`, `Paths`) and
//! blames a place of its own (`Replay::blamed`), so it writes none of
//! this. Written by the methods here alone.
//!
//! Time: O(1) for each method. Space: the positions entered, as deep as
//! the walk.

use luminus_rules_block_in_work::run::Spot;
use luminus_structures::Part;

use crate::here::{Positions, Stood};
use crate::log::CountKept;
use crate::value::Global;

/// Where the walk stands.
#[derive(Clone, Debug, Default)]
pub(crate) struct WalkPosition {
    /// The positions entered around what is typed now (`here.rs`).
    positions: Positions,
    /// Where the driver last said the walk stands (`Counting::at`), which
    /// a fault the walk logs blames (`CountKept::fault`).
    place: Spot,
    /// Where the function in work, or the one around the join points in
    /// work, is the body of `main`: the first thread its `Mask` names,
    /// where it has one. Its exits may leave what `main` may leave
    /// (`luminus_rules_typing`, `main_type.rs`, `left_in_main`).
    main: Option<Option<Global>>,
    /// The innermost lambda open around what is typed now, erased or not,
    /// by its number among the lambdas of the member.
    lambda: Option<u32>,
}

/// Where a walk taken up later stands (`CountStood`): what `Here` reads
/// of the positions around it, and the rest of where the walk stood.
#[derive(Clone, Copy, Debug)]
pub(crate) struct WalkStood {
    positions: Stood,
    place: Spot,
    main: Option<Option<Global>>,
    lambda: Option<u32>,
}

impl WalkStood {
    /// The innermost lambda open where the walk stood, by its number.
    pub(crate) fn lambda(&self) -> Option<u32> {
        self.lambda
    }
}

/// Where the walk stood at a mark is a copy of it, as deep as the walk.
impl Part for WalkPosition {
    type Mark = WalkPosition;

    fn mark(&mut self) -> WalkPosition {
        self.clone()
    }

    fn keep(&mut self, _: WalkPosition) {}

    fn back(&mut self, mark: WalkPosition) {
        *self = mark;
    }
}

impl WalkPosition {
    /// The positions entered around what is typed now.
    pub(crate) fn positions(&self) -> &Positions {
        &self.positions
    }

    /// The positions entered, for a rule to enter or leave one.
    pub(crate) fn positions_mut(&mut self) -> &mut Positions {
        &mut self.positions
    }

    /// Where the walk stands in the source.
    pub(crate) fn place(&self) -> Spot {
        self.place
    }

    /// Stands the walk at a spot of the source.
    pub(crate) fn stand_at(&mut self, place: Spot) {
        self.place = place;
    }

    /// Whether the function in work is the body of `main`, and the thread
    /// its `Mask` names first.
    pub(crate) fn main(&self) -> Option<Option<Global>> {
        self.main
    }

    /// Enters a function that is the body of `main`, or none: what stood
    /// around, to stand in again where it ends (`leave_main`).
    pub(crate) fn enter_main(&mut self, main: Option<Option<Global>>) -> Option<Option<Global>> {
        std::mem::replace(&mut self.main, main)
    }

    /// Leaves a function: the walk is again in the one around.
    pub(crate) fn leave_main(&mut self, around: Option<Option<Global>>) {
        self.main = around;
    }

    /// The innermost lambda open, by its number.
    pub(crate) fn lambda(&self) -> Option<u32> {
        self.lambda
    }

    /// Opens the lambda of this number: the one around it.
    pub(crate) fn enter_lambda(&mut self, number: u32) -> Option<u32> {
        self.lambda.replace(number)
    }

    /// Closes the innermost lambda: the one around it is innermost again.
    pub(crate) fn leave_lambda(&mut self, around: Option<u32>) {
        self.lambda = around;
    }

    /// Where a walk taken up later stands.
    pub(crate) fn stood(&self) -> WalkStood {
        WalkStood {
            positions: self.positions.stood(),
            place: self.place,
            main: self.main,
            lambda: self.lambda,
        }
    }

    /// Stands where a walk taken up later stood; where the walk stood
    /// before, to stand in again (`resumed`).
    pub(crate) fn resume(&mut self, stood: &WalkStood) -> WalkPosition {
        WalkPosition {
            positions: self.positions.resume(&stood.positions),
            place: std::mem::replace(&mut self.place, stood.place),
            main: std::mem::replace(&mut self.main, stood.main),
            lambda: std::mem::replace(&mut self.lambda, stood.lambda),
        }
    }

    /// Stands again where the walk stood before a walk taken up later.
    pub(crate) fn resumed(&mut self, before: WalkPosition) {
        let WalkPosition {
            positions,
            place,
            main,
            lambda,
        } = before;
        self.positions.resumed(positions);
        self.place = place;
        self.main = main;
        self.lambda = lambda;
    }

    /// No position and no lambda stands around: the walk of a member
    /// starts again, or the member is given up.
    pub(crate) fn restart(&mut self) {
        self.positions.restart();
        self.lambda = None;
    }
}

luminus_structures::field_setting!(
    /// Where the count stands in the source, for the extent of a walk
    /// (`luminus_structures`, `setting.rs`).
    pub(crate) CountPlace(Spot) for [] CountKept,
    |count| &mut count.walk.place
);
