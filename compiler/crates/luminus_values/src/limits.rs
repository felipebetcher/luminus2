//! The bounds a check runs within, and the tuning, which changes how it
//! runs and no answer. A bound only refuses: past one the answer is
//! that the check stopped (`Wrong::Bound`).
//!
//! What evaluation refuses is a `Wrong`: a bound passed, a term that is
//! not what its rule wrote, or a member read that is not declared. The
//! rules refuse more, and read these as theirs.
//!
//! tidy(costless): types: the limits of a check and what evaluation refuses

use luminus_structures::Stacks;

/// What evaluation refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Wrong {
    /// A bound of the check was passed.
    Bound(Budget),
    /// A term or a value is not what its rule made it: no rule wrote it.
    /// It holds the rule that read it so.
    Malformed(luminus_universe_levels::Malformed),
    /// A member read is not declared yet.
    Undeclared,
}

impl Wrong {
    /// `Malformed`, refused where the caller stands. O(1).
    #[must_use]
    #[track_caller]
    #[inline]
    pub(crate) fn malformed() -> Self {
        Self::Malformed(luminus_universe_levels::Malformed::here())
    }

    /// What the levels refuse, as evaluation refuses it. A level refused
    /// is the rules' to say; here it is malformed.
    #[must_use]
    #[inline]
    pub(crate) fn of_levels(wrong: luminus_universe_levels::Wrong) -> Self {
        match wrong {
            luminus_universe_levels::Wrong::Malformed(malformed) => Self::Malformed(malformed),
            luminus_universe_levels::Wrong::Level => Self::malformed(),
            luminus_universe_levels::Wrong::Steps => Self::Bound(Budget::Steps),
            luminus_universe_levels::Wrong::Stack => Self::Bound(Budget::Stack),
        }
    }
}

/// One budget of the run (`language/errors.md`, Limits): a field of
/// `Limits`, and a name the command sets it by. Passing one is LUS9002,
/// and the diagnostic names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Budget {
    /// `Limits::steps`.
    Steps,
    /// `Limits::stack`.
    Stack,
    /// `Limits::space`.
    Space,
    /// `Limits::unfoldings`.
    Unfoldings,
    /// `Limits::operations`.
    Operations,
    /// `Limits::merges`.
    Merges,
    /// `Limits::splits`.
    Splits,
}

impl Budget {
    /// Every budget, in the order of the fields of `Limits`.
    pub const ALL: [Self; 7] = [
        Self::Steps,
        Self::Stack,
        Self::Space,
        Self::Unfoldings,
        Self::Operations,
        Self::Merges,
        Self::Splits,
    ];

    /// The name the command sets it by: `--budget steps=N`.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Steps => "steps",
            Self::Stack => "stack",
            Self::Space => "space",
            Self::Unfoldings => "unfoldings",
            Self::Operations => "operations",
            Self::Merges => "merges",
            Self::Splits => "splits",
        }
    }

    /// The budget of a name, where there is one.
    #[must_use]
    #[inline]
    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|budget| budget.name() == name)
    }
}

/// A shortcut evaluation takes, which saves work and changes no answer:
/// with one off, evaluation takes the plain path it stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shortcut {
    /// What a term reads of its environment is kept (`reads.rs`).
    Kept,
    /// A member mentioned under one reading is one value (`member`).
    Mentions,
    /// A term in an environment is one value (`Nodes::suspended`).
    Values,
    /// What an elimination gives through a spine is kept.
    Through,
    /// That a neutral waits is kept.
    Stuck,
    /// A function the rules compute on closed numbers is computed in
    /// binary (`numbers.rs`).
    Computing,
}

/// What evaluation spends and how it runs, which the rules give from the
/// limits of the check: the steps, the bytes of the stack and the bytes
/// held, which only refuse; the room of each stack the walks grow, when
/// a collection runs, and the shortcuts taken, which change no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bounds {
    pub(crate) steps: u64,
    pub(crate) stack: usize,
    pub(crate) space: usize,
    pub(crate) stacks: Stacks,
    /// A collection runs once a run made this many nodes, or at every
    /// turn with none (`collect.rs`).
    pub(crate) during: usize,
    /// What a run may leave that nothing reaches, which the check then
    /// holds to its end.
    pub(crate) after: usize,
    /// The shortcuts off, by `Shortcut as u8`.
    pub(crate) off: u8,
}

impl Bounds {
    /// Spends `steps` steps, `stack` bytes of stack and `space` bytes
    /// held, on stacks of `stacks`, with a collection during a run each
    /// `during` nodes and after one that leaves `after`, and every
    /// shortcut taken.
    #[must_use]
    pub fn new(
        (steps, stack, space): (u64, usize, usize),
        stacks: Stacks,
        (during, after): (usize, usize),
    ) -> Self {
        Self {
            steps,
            stack,
            space,
            stacks,
            during,
            after,
            off: 0,
        }
    }

    /// The same, with a shortcut taken or not.
    #[must_use]
    #[inline]
    pub fn with(mut self, shortcut: Shortcut, on: bool) -> Self {
        let bit = 1 << shortcut as u8;
        if on {
            self.off &= !bit;
        } else {
            self.off |= bit;
        }
        self
    }

    /// Whether a shortcut is taken.
    #[inline]
    #[must_use]
    pub(crate) fn takes(self, shortcut: Shortcut) -> bool {
        self.off & (1 << shortcut as u8) == 0
    }

    /// The steps evaluation may take.
    #[inline]
    #[must_use]
    pub(crate) fn steps(self) -> u64 {
        self.steps
    }

    /// The bytes evaluation may hold.
    #[inline]
    #[must_use]
    pub(crate) fn space(self) -> usize {
        self.space
    }
}
