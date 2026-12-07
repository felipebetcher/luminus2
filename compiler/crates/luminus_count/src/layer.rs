//! The check at the layer of the count of uses: the layer of conversion
//! beneath, and what the count keeps: the log of the member in work,
//! what each body ran, the spots that leaned on a member not decided
//! yet, and whether a bracket closed on another check.
//!
//! Time: a mark is O(1); a rollback what was logged and kept since.
//! Space: the log.

use crate::log::StatementDepth;
use crate::log::{Count, CountMark};
use crate::memos::{CountMemos, CountMemosMark};
use luminus_conversion::layer::{ConversionLayer, ConvertingMark};
use luminus_structures::Part;
use luminus_work::entries::Leaned;
use luminus_work::layer::{Layer, Levels};
use luminus_work::run::Spot;

/// The check at the layer of the count of uses.
// tidy(layer): the third layer of the rules, which reaches `Converting`
pub struct Counting<'s> {
    below: ConversionLayer<'s>,
    /// The log of the count of uses of the member in work.
    pub(crate) count: Count,
    /// What the count keeps of the bodies it read (`memos.rs`).
    pub(crate) count_memos: CountMemos,
    /// Where what stands is refused where a member not decided yet, or a
    /// statement reserved in front, turns out an action: a call of it
    /// where nothing runs, in the order the rules told it (`lean`).
    leans_at: Vec<(Leaned, Spot)>,
    /// Whether a bracket closed on this check that opened on another
    /// (`bracket_closes`), or a statement was started inside a bracket
    /// (`statement_starts`): it ends no statement and is admitted nowhere.
    pub(crate) replaced: bool,
}

/// What a checkpoint holds of the layer of the count.
pub struct CountingMark<'s> {
    below: ConvertingMark<'s>,
    count: CountMark,
    memos: CountMemosMark,
    leans_at: usize,
}

luminus_structures::field_setting!(
    /// Where the count stands in the source, for the extent of a walk
    /// (`luminus_structures`, `setting.rs`).
    CountPlace(Spot) for ['s] Counting<'s>,
    |check| &mut check.count.place
);

impl<'s> Counting<'s> {
    pub(crate) fn new(below: ConversionLayer<'s>) -> Self {
        Self {
            below,
            count: Count::new(),
            count_memos: CountMemos::new(),
            leans_at: Vec::new(),
            replaced: false,
        }
    }

    /// Notes that what stands at a spot is refused where what it leaned
    /// on turns out an action: a call of it where nothing runs.
    pub(crate) fn lean(&mut self, leaned: Leaned, spot: Spot) {
        self.leans_at.push((leaned, spot));
    }

    /// The spots noted since this was last asked, each with what it
    /// leaned on, in the order they were noted (`lean`): the end of the
    /// block judges each (`Check::block_ends`).
    pub(crate) fn take_leans(&mut self) -> Vec<(Leaned, Spot)> {
        std::mem::take(&mut self.leans_at)
    }

    /// Where the count stands in the source: the spot an event logged now
    /// blames. O(1).
    pub(crate) fn count_place(&self) -> Spot {
        self.count.place
    }

    /// Runs `log` with the count standing at `place`, as where a part
    /// taken earlier stood. O(1) beside `log`.
    pub(crate) fn logged_at<T>(&mut self, place: Spot, log: impl FnOnce(&mut Self) -> T) -> T {
        luminus_structures::setting::with(self, CountPlace(place), log)
    }

    /// Whether the walk stands inside the record of a statement that
    /// declares types, which are not whole until it ends. O(1).
    pub(crate) fn declares(&mut self, declaring: bool) {
        self.count.declaring = declaring;
    }

    /// Whether a sequence that holds what may not end is walked, and
    /// whether a new value was named, since the member began: what its
    /// end reads. O(1).
    pub(crate) fn holding_and_new(&self) -> (bool, bool) {
        (self.count.sequences_holding > 0, self.count.new_values > 0)
    }

    /// A sequence that holds what may not end begins or ends. O(1).
    pub(crate) fn sequence_holds(&mut self, begins: bool) {
        match begins {
            true => self.count.sequences_holding += 1,
            false => self.count.sequences_holding -= 1,
        }
    }

    /// A term written back is read, or its reading ended: nothing in it
    /// is counted. O(1).
    pub(crate) fn reading_back(&mut self, begins: bool) {
        self.count.positions.reading_back(begins);
    }

    /// The copies the replays of the block demanded since they were last
    /// taken, each with the member whose body demanded it and the place
    /// of its call. O(1).
    pub(crate) fn take_demanded(&mut self) -> Vec<crate::replay::compiled::Demanded> {
        std::mem::take(&mut self.count.demanded)
    }

    /// The parts begun in the statement in work are forgotten, as a
    /// statement starts. O(the parts).
    pub(crate) fn forget_begun(&mut self) {
        self.count.begun.clear();
    }

    /// Says that a bracket closed on this check that opened on another,
    /// or a statement was started inside a bracket: it ends no statement
    /// and is admitted nowhere. O(1).
    pub(crate) fn mark_replaced(&mut self) {
        self.replaced = true;
    }

    /// The value of a definition at the top level begins: where a
    /// function may have keys. What it answers is given back to
    /// `definition_value_ends`. O(1).
    pub(crate) fn definition_value_begins(&mut self) -> Option<(usize, u32)> {
        let depth = self.count.positions.depth();
        self.count.definition.replace(depth)
    }

    /// The value of a definition at the top level ended. O(1).
    pub(crate) fn definition_value_ends(&mut self, around: Option<(usize, u32)>) {
        self.count.definition = around;
    }

    /// Enters the value of a definition at the top level whose type is
    /// found from it, `type_`, an unknown until the value is walked, none
    /// for a function written with its signature: the checker computes
    /// it where its type is `free`
    /// (`Computes::WhereFree`). The rule that takes the value says it is
    /// that (`SubjectKind::Computed`), which the replay reads; the walk
    /// stands in it meanwhile. Whether something was counted, for
    /// `found_definition_ends`. O(1).
    pub(crate) fn found_definition_begins(&mut self, type_: Option<crate::value::Value>) -> bool {
        let counted = self.count.positions.counted();
        if counted {
            self.count.positions.enter(crate::here::Standing::Constant {
                computes: crate::log::Computes::WhereFree,
                type_,
            });
        }
        counted
    }

    /// The walk of the value `found_definition_begins` entered ended.
    pub(crate) fn found_definition_ends(&mut self, counted: bool) {
        if counted {
            self.count.positions.leave_counted();
        }
    }

    /// A statement in front of the statement that began at `depth`
    /// begins, where nothing is erased: its events stand there. O(1).
    pub(crate) fn front_begins(&mut self, depth: StatementDepth) -> Option<u32> {
        let began = depth.0;
        // A statement where something is counted takes in front of it
        // only what was walked where something is: the term of one
        // written from where nothing is would run, and its events would
        // stand nowhere.
        if began.is_some() && !self.count.positions.counted() {
            self.count.front_out_of_place = true;
        }
        began
            .filter(|_| self.count.positions.counted())
            .map(|began| {
                self.count.push(crate::log::Event::Front { began });
                let front = self.count.events.len() as u32 - 1;
                self.count.fronts.push((began, front));
                front
            })
    }

    /// The statement in front ended. O(1).
    pub(crate) fn front_ends(&mut self) {
        self.count.push(crate::log::Event::EndFront);
        self.count.fronts.pop();
    }

    /// A member written inside the member in work begins, `whole` saying
    /// whether the part around was given whole. O(1).
    pub(crate) fn member_inside_begins(&mut self, member: luminus_terms::Member, whole: bool) {
        self.count.whole_around.push(whole);
        self.log(crate::log::Event::Member(member));
    }

    /// The member written inside ended: the part around is as whole as
    /// it was. O(1).
    pub(crate) fn member_inside_ends(&mut self) {
        self.log(crate::log::Event::EndMember);
        if self.count.whole_around.pop() == Some(true) {
            self.count.built_at = Some(self.count.events.len());
        }
    }

    /// A slot of the log for what may not end where a part is taken,
    /// said once a walk taken up later gives the part; none where the
    /// walk stands erased. O(1).
    pub(crate) fn holding_slot(&mut self) -> Option<u32> {
        self.count.positions.counted().then(|| {
            self.count.push(crate::log::Event::Holding);
            self.count.events.len() as u32 - 1
        })
    }

    /// Says what a slot of the log for what may not end holds: nothing,
    /// where it holds nothing yet, or what may not end at `place`. O(1).
    pub(crate) fn fill_holding_slot(&mut self, slot: u32, place: Option<Spot>) {
        if let Some(event) = self.count.events.get_mut(slot as usize) {
            match place {
                None => {
                    if matches!(event, crate::log::Event::Holding) {
                        *event = crate::log::Event::HoldsNothing;
                    }
                }
                Some(place) => *event = crate::log::Event::MayNotEnd { place },
            }
        }
    }

    /// Keeps what the body of a function ran (`memos.rs`).
    pub(crate) fn keep_ran(&mut self, function: luminus_terms::Term, ran: crate::action::Ran) {
        self.count_memos.keep_ran(function, ran);
    }

    /// Says that the type of its function calls through a binder.
    pub(crate) fn call_through(&mut self, local: crate::value::Local) {
        self.count_memos.call_through(local);
    }

    /// Notes that a statement reserved in front was leaned on. O(1).
    pub(crate) fn leans_on(&mut self, leaned: Leaned) {
        self.count.leans.push(leaned);
    }
}

impl<'s> std::ops::Deref for Counting<'s> {
    type Target = ConversionLayer<'s>;

    fn deref(&self) -> &ConversionLayer<'s> {
        &self.below
    }
}

impl<'s> std::ops::DerefMut for Counting<'s> {
    fn deref_mut(&mut self) -> &mut ConversionLayer<'s> {
        &mut self.below
    }
}

impl<'s> Layer<'s> for Counting<'s> {
    fn steps(&mut self) -> luminus_work::layer::Steps<'_, 's> {
        self.below.steps()
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.below.walk_stack()
    }
}

impl<'s> luminus_conversion::layer::HoldsConverting<'s> for Counting<'s> {
    #[inline]
    fn converting(&mut self) -> luminus_conversion::layer::Converting<'_, 's> {
        self.below.converting()
    }
}

/// The log of the count: what it logged since a mark stays where kept,
/// and goes where taken back (`Count::back`).
impl Part for Count {
    type Mark = CountMark;

    fn mark(&mut self) -> CountMark {
        Count::mark(self)
    }

    fn keep(&mut self, _: CountMark) {}

    fn back(&mut self, mark: CountMark) {
        Count::back(self, mark);
    }
}

impl<'s> luminus_work::layer::CheckpointPart<'s> for Counting<'s> {
    type Mark = CountingMark<'s>;

    /// Marks this layer and the ones beneath. Every field is named here.
    fn checkpoint_mark(&mut self) -> CountingMark<'s> {
        let below = self.below.checkpoint_mark();
        let Self {
            below: _,
            count,
            count_memos,
            leans_at,
            // What no attempt takes back.
            replaced: _,
        } = self;
        CountingMark {
            below,
            count: count.mark(),
            memos: count_memos.mark(),
            leans_at: leans_at.len(),
        }
    }

    /// Gives up what this layer and the ones beneath did since a mark.
    fn checkpoint_back(&mut self, mark: CountingMark<'s>, levels: Levels) {
        let CountingMark {
            below,
            count,
            memos,
            leans_at,
        } = mark;
        self.count.back(count);
        self.count_memos.back(memos);
        self.leans_at.truncate(leans_at);
        self.below.checkpoint_back(below, levels);
    }

    /// Keeps what this layer and the ones beneath did since a mark.
    fn checkpoint_kept(&mut self, mark: CountingMark<'s>) {
        let CountingMark {
            below,
            count,
            memos,
            // The leans stay as they are.
            leans_at: _,
        } = mark;
        self.below.checkpoint_kept(below);
        self.count.keep(count);
        self.count_memos.keep(memos);
    }
}

impl<'s> luminus_work::layer::Ends<'s> for Counting<'s> {
    type Beneath = ConversionLayer<'s>;

    /// Ends the check and gives back the layer of conversion.
    fn into_beneath(self) -> ConversionLayer<'s> {
        self.below
    }
}
