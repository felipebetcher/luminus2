//! Environments, the runs of values of a call, and the readings of
//! blocks: what a value is read in.
//!
//! **Environments.** A frame is a run of values and the environment
//! outside it; an environment is a frame and how many of its values are
//! visible, one at least, so that a scope has one environment. A call makes one frame over the run of its arguments, which it
//! does not copy, and a telescope fills one frame binder by binder. A
//! variable is found in one step for each frame between it and its binder.
//!
//! **Instances and sites.** An instance is one reading of a block: the
//! block in work, or the block of a member mentioned, under the instance
//! and the site of the mention. So the site of a value is a path, the
//! instance and the site its term writes, and no path is made until a
//! mention is opened. An instance is made once for each path, so one path
//! is one instance, and a level is one instance and one site of its block
//! (`level.rs`). A sort holds the level it stands at.
//!
//! Time: O(1) to make an environment; a variable is found in one step
//! for each frame between it and its binder.

use crate::nodes::{Frame, Instance};
use luminus_terms::Member;

/// The values a term is read in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Environment {
    pub(crate) frame: Option<Frame>,
    pub(crate) visible: u32,
}

impl Environment {
    #[inline]
    #[must_use]
    pub fn frame(&self) -> Option<Frame> {
        self.frame
    }

    #[inline]
    #[must_use]
    pub fn visible(&self) -> u32 {
        self.visible
    }
}

impl Environment {
    /// The environment of a closed term.
    pub const EMPTY: Self = Self {
        frame: None,
        visible: 0,
    };

    /// The environment of the first `visible` values of a frame that
    /// stands inside `outside`. With none visible it is `outside` itself,
    /// so that one scope is one environment: no environment shows a frame
    /// with nothing of it, and two environments of the same values in the
    /// same frames are equal.
    #[inline]
    pub fn of(outside: Self, frame: Frame, visible: u32) -> Self {
        if visible == 0 {
            outside
        } else {
            Self {
                frame: Some(frame),
                visible,
            }
        }
    }
}

/// A block read in a check: the block in work, or one it reaches.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Source(pub(crate) u32);

impl Source {
    /// Whether it is the block in work.
    #[inline]
    #[must_use]
    pub fn is_work(self) -> bool {
        self.0 == 0
    }
}

/// A member of a block read in a check.
#[derive(Clone, Copy, Debug)]
// tidy(decides global): the type itself and the result type of a function
pub struct Global {
    pub(crate) source: Source,
    pub(crate) member: Member,
}

// tidy(decides global): the type itself and the result type of a function
impl Global {
    #[inline]
    #[must_use]
    pub fn member(&self) -> Member {
        self.member
    }

    #[inline]
    #[must_use]
    pub fn source(&self) -> Source {
        self.source
    }
}

/// A member as a mention reads it: the member, and the reading of its
/// block, the instance its type and its body are read at. The block is
/// said once, by the reading: a mention is made from a term
/// (`State::mention_of`), by a rule at no site (`State::by_rule`), or
/// from a mention of the same block and a member its declarations name
/// (`State::constructor_mentions`, `former_mention`). No caller holds a
/// member of one block beside the reading of another, so none can pair
/// them. O(1) to read, 12 bytes.
#[derive(Clone, Copy, Debug)]
pub struct Mention {
    pub(crate) global: Global,
    pub(crate) reading: Instance,
}

impl Mention {
    /// The member mentioned.
    #[inline]
    // tidy(decides global): the type itself and the result type of a function
    pub fn global(self) -> Global {
        self.global
    }

    /// The reading of the member's block: the block in work, a block
    /// read under a mention, or the reading itself for a member of the
    /// block it reads.
    #[inline]
    pub fn reading(self) -> Instance {
        self.reading
    }

    /// What tells two mentions apart: the reading, the block and the
    /// member.
    #[inline]
    pub(crate) fn key(self) -> (Instance, u32, Member) {
        (self.reading, self.global.source.0, self.global.member)
    }
}

/// A run of values of the region: the arguments of a call. Its items
/// and its parts are asked of it and of the region
/// (`Region::argument`, `Region::arguments`, `first`, `skipping`,
/// `last`): where it starts among the values of the region is the
/// region's alone, so no reader adds a position to it and reads past
/// its end.
#[derive(Clone, Copy, Debug)]
pub struct Arguments {
    pub(crate) start: u32,
    pub(crate) count: u32,
}

impl Arguments {
    /// The first `count` values of the run; none where it holds fewer.
    #[inline]
    #[must_use]
    pub fn first(self, count: u32) -> Option<Self> {
        (count <= self.count).then_some(Self {
            start: self.start,
            count,
        })
    }

    /// The values of the run past its first `count`; none where it holds
    /// fewer.
    #[inline]
    #[must_use]
    pub fn skipping(self, count: u32) -> Option<Self> {
        Some(Self {
            start: self.start + count,
            count: self.count.checked_sub(count)?,
        })
    }

    #[inline]
    #[must_use]
    pub fn count(&self) -> u32 {
        self.count
    }
}

impl Arguments {
    pub const NONE: Self = Self { start: 0, count: 0 };
}
