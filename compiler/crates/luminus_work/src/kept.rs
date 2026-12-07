//! What the layer of work keeps beside the writer, the machine and the
//! open entries (`WorkKept`): the attempts of the check, its limits, the
//! spot the driver stands at, the sites made, what is in force, the rows
//! asked and the identity of the check. Its fields are private to this
//! module: every read and write of them is a method here, which takes
//! this part alone, so a rule that needs only these takes no more.
//!
//! What an attempt takes back of it: the attempts and the limits
//! (`Part`).
//!
//! Time: O(1) for each method but those that say their own. Space: one
//! range for each attempt given up that no later one covers, a pair for
//! each site made and a row for each row asked.

use luminus_structures::{Part, Set};
use luminus_terms::{Member, Site};

use crate::rules_in_force::{InForce, InForceForBlock};
use crate::run::{Limits, Spot, Wrong};
use crate::stated::{RowsInForce, StatedRow};

/// What the layer of work keeps beside the writer, the machine and the
/// open entries.
pub struct WorkKept<'s> {
    /// The limits of the definition in work (`within`): its budgets,
    /// which only refuse, and the tuning. Evaluation spends what they
    /// give it (`Limits::bounds`).
    limits: Limits,
    /// The attempts made and given up, by their serials (`Attempts`):
    /// what a rule handed out inside one given up is refused where it is
    /// taken.
    serials: Attempts,
    /// The spot the driver stands at (`Check::at`): where a walk taken
    /// up stands, which is not the spot its count blames.
    standing: Spot,
    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at, in the order made (`site_made`).
    sites_made: Vec<(Site, Spot)>,
    /// What is in force for the block in work, the rules of computation
    /// and the rows the library answers (`InForceForBlock`): made with
    /// the check.
    in_force: InForceForBlock<'s>,
    /// Each row a rule asked since the driver last took them, once, in
    /// the order asked (`rows_asked_since`).
    // tidy(table): no answer: each row a rule asked since the driver last took them
    rows_asked: Set<StatedRow>,
    /// The identity of the check, one for each made in the run
    /// (`Identity`): what a bracket lends and a part was made in is this
    /// check, and no other put in its place.
    identity: Identity,
}

/// The identity of a check. A bracket lends the check to code that is
/// given it whole (`typing/brackets.rs`, `Driver`), which could put
/// another check in its place; a bracket that closes on a check other
/// than the one it opened on leaves that one unable to end a statement
/// or to be admitted, and the one it opened on keeps its bracket open, so
/// neither stands (`bracket_closes`). A part is taken only by the check
/// it was made in (`Check::take`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Identity(u64);

impl Identity {
    fn next() -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        Self(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

/// The attempts of a check, each a checkpoint, by a serial that is never
/// made again: those open, innermost last, and the serials given up, as
/// ranges. Checkpoints nest, so one given up takes every serial made
/// since with it, and the serials given up are disjoint ranges in order.
/// What a rule hands its driver (`Typed`, `Expected`, `Later`, `Began`,
/// `Subject`, `WalkGave`, `Comparison`, `Owed`, `Raised`) holds the
/// serial of the innermost attempt open where it was made, and so does
/// every step of a rule and every sequence open, by the one wrapper that
/// holds a rule handed out (`luminus_typing`, `InAttempt`); a rule
/// refuses it where that attempt was given up (`WorkKept::alive`): what
/// it names, terms, values, refinements, positions and records of the
/// log, were taken back, and their numbers may name others since. No
/// type can say whether the attempt lives: an attempt is a run of the
/// driver's code, and what it answers is the driver's. O(1) to open or
/// keep an attempt, O(the ranges it covers) to give one up, and O(log of
/// the ranges) to ask of a serial. Space: one range for each attempt
/// given up that no later one covers.
///
/// An attempt may walk a part whose failure is said
/// (`innermost_attempt_is_a_part`): its driver gives it up only where the
/// walk said an error, which refuses the block. Those open are kept with
/// the members the block had where each opened, innermost last.
#[derive(Clone, Debug, Default)]
struct Attempts {
    made: u32,
    open: Vec<u32>,
    given_up: Vec<(u32, u32)>,
    parts: Vec<(u32, usize)>,
}

impl Attempts {
    /// The innermost attempt open; none is 0.
    fn now(&self) -> u32 {
        self.open.last().copied().unwrap_or(0)
    }

    fn opens(&mut self) -> u32 {
        self.made += 1;
        self.open.push(self.made);
        self.made
    }

    fn kept(&mut self, serial: u32) {
        if let Some(at) = self.open.iter().rposition(|open| *open == serial) {
            self.open.truncate(at);
        }
        while self.parts.last().is_some_and(|(part, _)| *part >= serial) {
            self.parts.pop();
        }
    }

    fn given_up(&mut self, serial: u32) {
        self.kept(serial);
        while self
            .given_up
            .last()
            .is_some_and(|(start, _)| *start >= serial)
        {
            self.given_up.pop();
        }
        self.given_up.push((serial, self.made));
    }

    /// Whether the attempt of this serial, or one around it where it was
    /// made, was given up.
    fn outlived(&self, serial: u32) -> bool {
        let after = self.given_up.partition_point(|(start, _)| *start <= serial);
        after > 0 && self.given_up[after - 1].1 >= serial
    }
}

/// An attempt opens with a mark, by its serial, and is kept or given up
/// with it.
impl Part for Attempts {
    type Mark = u32;

    fn mark(&mut self) -> u32 {
        self.opens()
    }

    fn keep(&mut self, serial: u32) {
        self.kept(serial);
    }

    fn back(&mut self, serial: u32) {
        self.given_up(serial);
    }
}

/// Where what the layer of work keeps stood at a mark: the attempt it
/// opened and the limits.
pub struct WorkKeptMark {
    serial: u32,
    limits: Limits,
}

/// An attempt opens with a mark of what the layer keeps and is kept or
/// given up with it. Every field is named in `mark`, so one added does
/// not compile until it says how it comes back. O(1) to mark and keep,
/// O(the ranges an attempt covers) to give one up.
impl Part for WorkKept<'_> {
    type Mark = WorkKeptMark;

    fn mark(&mut self) -> WorkKeptMark {
        let Self {
            limits,
            serials,
            // The driver says where it stands, and a site made stays in
            // the builder, given up or not.
            standing: _,
            sites_made: _,
            // Made with the check.
            in_force: _,
            // Told whatever came of the attempt, as what was read.
            rows_asked: _,
            // A check is the one it is.
            identity: _,
        } = self;
        WorkKeptMark {
            serial: serials.mark(),
            limits: *limits,
        }
    }

    /// The limits are as the attempt left them.
    fn keep(&mut self, mark: WorkKeptMark) {
        self.serials.keep(mark.serial);
    }

    fn back(&mut self, mark: WorkKeptMark) {
        self.serials.back(mark.serial);
        self.limits = mark.limits;
    }
}

impl<'s> WorkKept<'s> {
    /// What a new check keeps, under `limits`, with what is in force for
    /// its block.
    pub(crate) fn new(limits: Limits, in_force: InForceForBlock<'s>) -> Self {
        Self {
            limits,
            serials: Attempts::default(),
            standing: Spot::default(),
            sites_made: Vec::new(),
            in_force,
            rows_asked: Set::new(),
            identity: Identity::next(),
        }
    }

    /// How many checkpoints are open, the attempts open: the engine of
    /// the replay runs only where none is (`count_finished`), so none has
    /// to take it back.
    #[must_use]
    pub fn attempts(&self) -> u32 {
        self.serials.open.len() as u32
    }

    /// The innermost attempt open; none is 0.
    #[must_use]
    pub fn attempt_now(&self) -> u32 {
        self.serials.now()
    }

    /// The innermost attempt open walks a part whose failure is said: its
    /// driver gives it up only where the walk said an error, which
    /// refuses the block (`luminus_checker_state`, `failing`). `members`
    /// is how many members the block in work has made.
    pub(crate) fn innermost_attempt_is_a_part(&mut self, members: usize) {
        let now = self.serials.now();
        if now == 0
            || self
                .serials
                .parts
                .last()
                .is_some_and(|(part, _)| *part == now)
        {
            return;
        }
        self.serials.parts.push((now, members));
    }

    /// Whether an attempt open may take back what is done now of a
    /// member: one that is no part whose failure is said is open, or the
    /// member was reserved before the innermost attempt opened. A part
    /// given up takes back a member reserved inside it with all it made,
    /// and refuses the block, so what is done of that member then is read
    /// by no block admitted.
    #[must_use]
    pub fn may_take_back(&self, member: Member) -> bool {
        let serials = &self.serials;
        serials.open.len() != serials.parts.len()
            || serials
                .parts
                .last()
                .is_some_and(|(_, members)| member.index() < *members)
    }

    /// The identity of the check.
    #[must_use]
    pub fn identity(&self) -> Identity {
        self.identity
    }

    /// Refuses what was made in an attempt given up: that attempt, or one
    /// around it (`Attempts`). O(log of the attempts given up).
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was.
    pub fn alive(&self, serial: u32) -> Result<(), Wrong> {
        match serial != 0 && self.serials.outlived(serial) {
            true => Err(Wrong::Misplaced),
            false => Ok(()),
        }
    }

    /// Each site of the block in work the rules made, with the spot the
    /// driver stood at when it was made, in the order made.
    #[must_use]
    pub(crate) fn sites_made(&self) -> &[(Site, Spot)] {
        &self.sites_made
    }

    /// Notes a site of the block in work a rule made, with the spot the
    /// driver stands at.
    pub fn site_made(&mut self, site: Site) {
        self.sites_made.push((site, self.standing));
    }

    /// The spot the driver stands at.
    #[must_use]
    pub fn driver_spot(&self) -> Spot {
        self.standing
    }

    /// The driver stands at `spot` from here (`Check::at`).
    pub fn stand_at(&mut self, spot: Spot) {
        self.standing = spot;
    }

    /// The member that answers a row, told to the driver
    /// (`rows_asked_since`). O(1) expected.
    ///
    /// # Errors
    ///
    /// As `RowsInForce::member`.
    pub fn stated_row(
        &mut self,
        row: StatedRow,
    ) -> Result<Option<(&'s std::sync::Arc<luminus_terms::Block>, Member)>, Wrong> {
        self.rows_asked.insert(row);
        Ok(self.in_force.rows.member(row)?)
    }

    /// The rows the rules asked since this was last asked, each once, in
    /// the order first asked. O(the rows).
    pub fn rows_asked_since(&mut self) -> Vec<StatedRow> {
        self.rows_asked.drain().collect()
    }

    /// The members the library answers rows with.
    #[must_use]
    pub fn rows_stated(&self) -> &RowsInForce<'s> {
        &self.in_force.rows
    }

    /// The rules of computation in force for the block in work.
    #[must_use]
    pub fn rules_of_computation(&self) -> InForce<'s> {
        self.in_force.rules
    }

    /// The limits of the definition in work: each budget of the run, or
    /// `n` times each under `budget(n)`.
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// The limits from here on, with the tuning the check had: the
    /// budgets the machine is given whole again (`Work::within`).
    pub(crate) fn within(&mut self, limits: Limits) {
        self.limits = Limits {
            tuning: self.limits.tuning,
            ..limits
        };
    }
}
