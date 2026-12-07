//! The stack of the machine of conversion (`machine.rs`): how a pair is
//! compared (`Mode`), what a step comes to (`Step`), what a rule does
//! once a pair it asked is answered (`Rest`), and the places of the
//! pairs a rule compares several of (`Cursor`). Every rule of
//! comparison speaks these, and the machine alone runs them.
//!
//! Time: O(1) for each method. Space: one entry for each rest on the
//! stack.

use crate::comparison::arguments::ArgumentsRest;
use crate::comparison::arguments::BindersRest;
use crate::comparison::arguments::TelescopesRest;
use crate::comparison::machine::{SidesRest, Turn};
use crate::comparison::matches::ArmsRest;
use crate::comparison::matches::CastsRest;
use crate::comparison::matches::ReadsRest;
use crate::comparison::readings::No;
use crate::comparison::spines::SpineRest;
use crate::comparison::undecided::Conversion;
use crate::comparison::waiting::EtaRest;
use crate::value::Value;

/// How a pair is compared.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    /// Definitions are opened as needed, and two calls of one definition
    /// are first tried as written.
    Lazy,
    /// Nothing is opened and no unknown solved: equal, or not shown.
    AsWritten,
    /// Every definition is opened.
    Opened,
}

/// What a step of conversion comes to (`Check::machine`).
pub(super) enum Step<A = No> {
    /// The answer of what was asked last: the turn on top of the stack
    /// ends with it, or the rest on top is taken up with it.
    Answer(Conversion<A>),
    /// The answer is that of another pair, in the same turn, with
    /// `before` holding too. `keeps` says the pair is the one asked,
    /// opened: it is compared in the direction the first was.
    Pair {
        before: Conversion<A>,
        left: Value,
        right: Value,
        mode: Mode,
        keeps: bool,
    },
    /// A pair compared in a turn of its own. Its answer goes to the rest
    /// on top of the stack; where a turn is on top, it is that turn's
    /// answer.
    Ask {
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    },
}

/// The places of `count` pairs, taken first to last: the pairs of a
/// comparison of several are a telescope (the top of `machine.rs`).
#[derive(Clone, Copy)]
pub(super) struct Cursor {
    taken: u32,
    pub(super) count: u32,
}

impl Cursor {
    pub(super) fn new(count: u32) -> Self {
        Self { taken: 0, count }
    }

    /// The next place, none once every one is taken.
    pub(super) fn next(&mut self) -> Option<u32> {
        if self.taken == self.count {
            return None;
        }
        self.taken += 1;
        Some(self.taken - 1)
    }
}

/// What a rule of conversion does once a pair it asked is answered: an
/// entry of the stack of the machine. Each holds what its rule held
/// across the pair, and the answer of the pairs it compared so far.
pub(super) enum Rest<A> {
    Turn(Turn<A>),
    /// Two runs of arguments, a pair at a time.
    Arguments(ArgumentsRest<A>),
    /// Two function types or tuple types, binder by binder, then the
    /// results and the kinds.
    Binders(BindersRest<A>),
    /// Two telescopes, binder by binder, then the results.
    Telescopes(TelescopesRest<A>),
    /// The sides of two equalities, with the rows found where they are
    /// compared inside rows: the largest rest, and a rare one.
    Sides(Box<SidesRest<A>>),
    /// The rows of two equalities, in work: `of_types` says the pair is
    /// one of `rows_in_work`.
    Rows {
        of_types: bool,
    },
    /// A pair compared with its levels aside (`levels_aside`).
    LevelsAside,
    /// Two values that wait on one head, compared as written: their
    /// spines, then the mentions of the definition at their head.
    Written {
        left: Value,
        right: Value,
    },
    /// Two values that wait and differ as written: equal where their
    /// type has one value.
    UnlessOneValue {
        waiting: Value,
    },
    /// Two values that wait and that neither opens: a cast between two
    /// function types answers by eta where they differ as written.
    Unopened {
        left: Value,
        right: Value,
        mode: Mode,
    },
    /// Two values of one head, opened: at last, the two are one where
    /// their arguments are.
    Opened {
        left: Value,
        right: Value,
    },
    /// What the arguments of two values of one head answered at last,
    /// beside the answer of the two opened.
    AtLast {
        opened: Conversion<A>,
    },
    /// A level of two spines of one shape so far.
    Spine(SpineRest<A>),
    /// What two cases of one term read of their environments.
    Reads(ReadsRest<A>),
    /// Two cases of two terms, arm by arm.
    Arms(ArmsRest<A>),
    /// The two types and the value of two casts.
    Casts(CastsRest<A>),
    /// The fields of a constructor or a tuple against those of a value
    /// that waits (eta); the last is a pair of the turn.
    Eta(EtaRest<A>),
}
