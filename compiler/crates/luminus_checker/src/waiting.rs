//! The answers of questions that evaluation and conversion read: the
//! layout of a type (`layout.rs`) and a property of a type
//! (`features/properties`). Each is a question of the engine, which a rule
//! answers by asking what it needs.
//!
//! A computation reads an answer in one of two ways, by how it is
//! written.
//!
//! **A waiting computation** (`#[waits]`: evaluation, conversion,
//! unification, the reading of a decided hole and what they call) runs
//! on the frame stack of a run (`luminus_rules::runs`): the run of the
//! rule that awaits it, which the engine drives (`luminus_rules`,
//! `driving.rs`). It reads an answer as a reply its run received, or,
//! where the run holds none, asks the question and waits in place for the
//! answer (`Reader::reply`). The run carries the replies it received and
//! where a refusal of a property is placed (`Computing`, its state). What
//! the run read is kept beside it while it waits (`World`, `Runs`).
//!
//! **The words of a fault**, written once the rules ended, run a
//! waiting computation with no rule to drive it (`for_words`): where it
//! would wait for an answer, the run is dropped, and the words say
//! nothing of what it would have given.
//!
//! A computation is a pure function of its arguments and the replies it
//! holds, so what a rule says, and what it asks, follow from its
//! question and the replies it received, and from nothing another rule
//! did.
//!
//! **What is kept for every rule** (`evaluate.rs`, the store's memos) is
//! what a computation that ended gave, with the answers it read
//! (`Reads`; in a run, `READS`). A reader that finds it kept reads those
//! answers again from its own replies: the first it holds no reply to
//! stops it, or makes it wait, as a computing reader would there first.
//!
//! Time: one lookup for each answer read; for each wait of a run, the
//! answers it read since it was taken up written out and back. Space:
//! the replies of each run, the answers each kept value read.

use std::cell::RefCell;

use luminus_rules::{
    Begun, Cost, Driven, HoldsNoRegion, Reason, Refusal, Root, Spending, Spent, Value as _,
    ValueId, ask, drive, final_value, lead, waits,
};
use luminus_structures::{Array, Dictionary, Handle, Kept};

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::OfType;
use crate::layout::{LaidOut, Laying};
use crate::values::Paid;
use crate::world::{Asked, Wrong};

/// A question a computation reads the answer of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Wanted {
    Layout(Laying),
    Property(OfType),
    /// What a hole stands for, once it is told (`holes.rs`).
    Hole(luminus_rules::Cell),
    /// The kind at a site of the block (`KindAt`).
    Kind(luminus_rules::Cell),
    /// A fact of a member of the block in work (`member_facts.rs`).
    Member(crate::member_facts::MemberFact),
    /// Which members of the elaborator's block are actions, as its try
    /// states them (`features/actions.rs`).
    Actions,
    /// That the run has paid what a value kept cost (`Reader::pay`): kept
    /// in the run's state as a reply is, so a copy of the run shares it,
    /// and never asked.
    Paid(Handle<Paid>),
    /// What the elaborator's renamer wrote of a value in a walk
    /// (`Renaming`): kept in the run's state as a reply is, so a copy of a
    /// paused run keeps what it found, and what another copy found after
    /// it is not read.
    Renaming(Renaming),
}

/// The questions a kept value read, each once, in the order it read them,
/// each with the answer it read. A hole is told in the space of an
/// attempt, and another attempt may tell it another term, while the
/// store of values is shared by every attempt: a reader takes a kept
/// value only where it reads the same answers (`Reader::reread`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Reads(pub(crate) Option<Handle<Box<[Answered]>>>);

/// A question read, with the answer it was read to have.
pub(crate) type Answered = (Wanted, ValueId);

/// What a run carries (`luminus_rules::Run::state`): the replies it
/// received, and what the elaborator's renamer wrote in its walks, where a refusal of a property is placed, the question it
/// waits for, where its reads start in `READS`, and, while it waits, the
/// reads it made since it was taken up. It is saved with the run where it
/// waits.
#[derive(Clone, Copy, Debug)]
pub struct Computing {
    replies: Dictionary<Wanted, ValueId>,
    /// The question of the rule the run answers, once it reads it
    /// (`Here::in_run`).
    pub(crate) at: Option<Asked>,
    waits_on: Option<Wanted>,
    reads: usize,
    saved: Array<Wanted>,
    /// Where its values kept read start in `PAYING`, and, while it waits,
    /// those it read since it was taken up.
    paying: u32,
    saved_paying: Array<(Handle<Paid>, Cost)>,
}

impl Computing {
    /// A run that has received nothing, its reads from where `READS`
    /// stands.
    fn starting() -> Computing {
        Computing {
            replies: Dictionary::new(),
            at: None,
            waits_on: None,
            reads: reads_now(),
            saved: Array::new(),
            paying: paying_now(),
            saved_paying: Array::new(),
        }
    }
}

/// A value met in a walk of the elaborator's renamer (`luminus_elaboration`,
/// `rename.rs`): the handle of what names it there, the walk, the value
/// and the binders inside the solution it stands under, which the
/// elaborator interns.
pub type Renaming = ValueId;

impl World<'_> {
    /// What the run in work wrote of `key`, where it wrote it.
    pub fn renaming_kept(
        &self,
        region: luminus_rules::Region<'_>,
        key: Renaming,
    ) -> Option<ValueId> {
        region.state(|computing: &mut Computing| {
            computing.replies.get(&Wanted::Renaming(key), &self.kept)
        })
    }

    /// That the run in work wrote `renamed` of `key`.
    pub fn renaming_keep(
        &self,
        region: luminus_rules::Region<'_>,
        key: Renaming,
        renamed: ValueId,
    ) {
        region.state(|computing: &mut Computing| {
            computing.replies = computing
                .replies
                .insert(Wanted::Renaming(key), renamed, self);
        });
    }
}

/// The runs of the checker's rules: each carries what it read, kept
/// beside the run in `READS` while it works and in its state while it
/// waits, so another run on the thread works on the top of `READS`.
impl luminus_rules::Runs for World<'_> {
    type State = Computing;
    /// Each step of evaluation spends one: a node evaluated, a head
    /// opened, besides the work a rule says it does; how a rule is cut
    /// into calls spends nothing.
    const SPENDS: luminus_rules::Spends = luminus_rules::Spends::Work;
    /// About twice the most a run spends that ends within it over the
    /// measure (2.3 million, one block; every other under 71,000).
    const FUEL: u64 = 1 << 22;

    fn kept(&self) -> &Kept {
        &self.kept
    }

    fn starting(&self) -> Computing {
        Computing::starting()
    }

    fn paused(&self, state: &mut Computing) {
        state.saved = READS.with(|reads| {
            let mut reads = reads.borrow_mut();
            let saved = Array::of(reads[state.reads..].iter().copied(), self);
            reads.truncate(state.reads);
            saved
        });
        state.saved_paying = PAYING.with(|paying| {
            let mut paying = paying.borrow_mut();
            let floor = state.paying as usize;
            let saved = Array::of(paying[floor..].iter().copied(), self);
            paying.truncate(floor);
            saved
        });
    }

    fn taken_up(&self, state: &mut Computing) {
        state.reads = READS.with(|kept| {
            let mut kept = kept.borrow_mut();
            let floor = kept.len();
            kept.extend_from_slice(state.saved.read(self));
            floor
        });
        state.paying = PAYING.with(|kept| {
            let mut kept = kept.borrow_mut();
            let floor = u32::try_from(kept.len()).expect("fewer values kept read than 2^32");
            kept.extend_from_slice(state.saved_paying.read(self));
            floor
        });
    }

    fn ended(&self, state: Computing, spent: u64) {
        READS.with(|reads| reads.borrow_mut().truncate(state.reads));
        PAYING.with(|paying| paying.borrow_mut().truncate(state.paying as usize));
        MOST_SPENT.with(|most| most.set(most.get().max(spent)));
    }

    fn spent(&self, state: Computing) -> Refusal {
        match state.at {
            Some(at) => self.fault(at, Wrong::Bound),
            None => self.block_fault(None, Wrong::Bound),
        }
    }
}

std::thread_local! {
    /// The answers the runs of computations on this thread read, in
    /// order, each run's from where its state says (`Computing::reads`):
    /// what a value kept for every rule records it read. A run owns their
    /// top while it works, and leaves them as it found them; the run keeps
    /// them in its state where it waits (`Runs::paused`).
    static READS: RefCell<Vec<Wanted>> = const { RefCell::new(Vec::new()) };
}

std::thread_local! {
    /// The values kept the runs of computations on this thread read, each
    /// with what reading it cost the run, in order, each run's from where
    /// its state says (`Computing::paying`): what a value kept computed
    /// now records it read (`Paid`). A run owns their top while it works,
    /// and keeps them in its state where it waits, as `READS`.
    static PAYING: RefCell<Vec<(Handle<Paid>, Cost)>> = const { RefCell::new(Vec::new()) };
}

std::thread_local! {
    /// The most fuel the run of one rule spent on this thread
    /// since the measure last read it: no rule reads it.
    static MOST_SPENT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The most fuel the run of one rule spent since the last call,
/// for the measure (`measure.rs`).
pub(crate) fn most_fuel_spent() -> u64 {
    MOST_SPENT.with(|most| most.replace(0))
}

fn paying_now() -> u32 {
    PAYING.with(|paying| {
        u32::try_from(paying.borrow().len()).expect("fewer values kept read than 2^32")
    })
}

fn reads_now() -> usize {
    READS.with(|reads| reads.borrow().len())
}

/// `result`, its fault given to the caller to read, and what keeps a
/// computation from ending passed on: the words it read past their bound
/// (`Wrong::Bound`), or an answer refused. A caller that reads a fault as
/// "no" reads it through this.
pub(crate) fn caught<T>(result: Result<T, Wrong>) -> Result<Result<T, Wrong>, Wrong> {
    match result {
        Err(halt @ (Wrong::Bound | Wrong::Refused(_))) => Err(halt),
        result => Ok(result),
    }
}

/// `result`, its fault given to the caller to read, and an answer the
/// computation read that was refused passed on as the refusal of the
/// rule. A rule that reads a fault as "no" and refuses with the refusal
/// as it was reads it through this.
pub fn passed<T>(result: Result<T, Wrong>) -> Result<Result<T, Wrong>, Refusal> {
    match result {
        Err(Wrong::Refused(refusal)) => Err(refusal),
        result => Ok(result),
    }
}

impl Reader<'_, '_> {
    /// Where the answers the run reads from here on start, counted from
    /// its own first.
    /// Where the run's values read and its spending stand, to count what a
    /// computation from here costs (`paid_since`).
    pub(crate) fn paying_mark(self) -> (usize, Spending) {
        let floor = self
            .region
            .state(|computing: &mut Computing| computing.paying);
        ((paying_now() - floor) as usize, self.region.spending())
    }

    /// What the run computed since `mark` cost, as a node, which the run
    /// has paid, and what it spent: its own work is what it spent less what
    /// the values kept it read cost it, each taken off `PAYING`.
    pub(crate) fn paid_since(self, mark: (usize, Spending)) -> (Handle<Paid>, Cost) {
        let (paid, spent) = self.cost_since(mark, None);
        let node = self.world.store.paid.intern(paid);
        self.paid_now(node);
        (node, spent)
    }

    /// What the run computed since `mark` cost and what it spent, as
    /// `paid_since` counts them, with no node made: `then`, a node it built
    /// and paid since and what that cost, read after what it read.
    pub(crate) fn cost_since(
        self,
        (mark, spending): (usize, Spending),
        then: Option<(Handle<Paid>, Cost)>,
    ) -> (Paid, Cost) {
        let floor = self
            .region
            .state(|computing: &mut Computing| computing.paying) as usize;
        let mut read: Vec<(Handle<Paid>, Cost)> =
            PAYING.with(|paying| paying.borrow_mut().split_off(floor + mark));
        read.extend(then);
        let spent = self.region.cost_since(spending);
        let own = read.iter().fold(spent, |own, &(_, cost)| own.less(cost));
        let paid = Paid {
            own,
            read: read.iter().map(|&(node, _)| node).collect(),
        };
        (paid, spent)
    }

    /// That the computation in work read the value kept `node`, which cost
    /// the run `cost`.
    pub(crate) fn read_paid(self, node: Handle<Paid>, cost: Cost) {
        PAYING.with(|paying| paying.borrow_mut().push((node, cost)));
    }

    /// That the run has paid `node`, a node it built of nodes it paid.
    pub(crate) fn paid_by_run(self, node: Handle<Paid>) {
        self.paid_now(node);
    }

    /// That the run has paid `node`.
    fn paid_now(self, node: Handle<Paid>) {
        let world = self.world;
        self.region.state(|computing: &mut Computing| {
            computing.replies = computing.replies.insert(Wanted::Paid(node), ().id(), world);
        });
    }

    /// `node` paid, a value kept the run reads: what it cost of its own and
    /// of each node it read, each the run has not paid yet, once, so the run
    /// spends what computing it would. What it spent. O(the nodes newly
    /// paid).
    pub(crate) fn pay(self, node: Handle<Paid>) -> Result<Cost, Wrong> {
        let world = self.world;
        let mut spent = Cost::default();
        let mut pending = vec![node];
        while let Some(node) = pending.pop() {
            let paid = self.region.state(|computing: &mut Computing| {
                computing.replies.get(&Wanted::Paid(node), &world.kept)
            });
            if paid.is_some() {
                continue;
            }
            self.paid_now(node);
            let Paid { own, read } = world.store.paid.get(node);
            self.region.spend_cost(*own).map_err(|Spent| Wrong::Bound)?;
            spent = spent + *own;
            pending.extend(read.iter().copied());
        }
        Ok(spent)
    }

    pub(crate) fn read_mark(self) -> usize {
        reads_now()
            - self
                .region
                .state(|computing: &mut Computing| computing.reads)
    }

    /// The questions the run read since `mark`, each once, in the order
    /// read, each with the answer the run holds: every question read is
    /// one it holds a reply to.
    pub(crate) fn read_since(self, mark: usize) -> Reads {
        let world = self.world;
        let (floor, replies) = self
            .region
            .state(|computing: &mut Computing| (computing.reads, computing.replies));
        let mut first: Vec<Answered> = Vec::new();
        READS.with(|reads| {
            for &wanted in &reads.borrow()[floor + mark..] {
                if first.iter().all(|&(read, _)| read != wanted) {
                    let answer = replies
                        .get(&wanted, &world.kept)
                        .expect("a question read is one the run holds a reply to");
                    first.push((wanted, answer));
                }
            }
        });
        world.store.reads(first)
    }

    /// The answer of `wanted` where the rule has received it, read as
    /// `reply` reads it; none where it has not.
    pub(crate) fn held(self, wanted: Wanted) -> Option<ValueId> {
        let world = self.world;
        let held = self
            .region
            .state(|computing: &mut Computing| computing.replies.get(&wanted, &world.kept))?;
        READS.with(|reads| reads.borrow_mut().push(wanted));
        Some(held)
    }

    /// The answer of `wanted`, in a run: as the rule received it, or, where
    /// it holds no reply to it, asked, and waited for in place. A refusal
    /// of it is the rule's (`Wrong::Refused`).
    #[waits]
    pub(crate) fn reply(self, wanted: Wanted) -> Result<ValueId, Wrong> {
        self.world.reply(self.region, wanted).await
    }

    /// Reads again, in a run, the questions a kept value read, each as
    /// `reply` reads it, up to the first whose answer is not the one the
    /// value read: whether the value is the run's.
    #[waits]
    pub(crate) fn reread(self, reads: Reads) -> Result<bool, Wrong> {
        let read = self.world.store.reads_of(reads);
        for index in 0..read.len() {
            let (wanted, answer) = read[index];
            if self.reply(wanted).await? != answer {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl World<'_> {
    /// The answer of `wanted`, in the run of `region`, as `Reader::reply`
    /// reads it.
    #[waits]
    pub(crate) fn reply<'w>(
        &'w self,
        region: luminus_rules::Region<'w>,
        wanted: Wanted,
    ) -> Result<ValueId, Wrong> {
        let world = self;
        let (held, at) = region.state(|computing: &mut Computing| {
            (computing.replies.get(&wanted, &world.kept), computing.at)
        });
        let answer = match held {
            Some(answer) => answer,
            None => {
                region.state(|computing: &mut Computing| computing.waits_on = Some(wanted));
                let answer = answer_of(at, wanted, world).await.map_err(Wrong::Refused)?;
                region.state(|computing: &mut Computing| {
                    computing.waits_on = None;
                    computing.replies = computing.replies.insert(wanted, answer, world);
                });
                answer
            }
        };
        READS.with(|reads| reads.borrow_mut().push(wanted));
        Ok(answer)
    }
}

/// The answer of `wanted`, asked; a refusal of a property that names no
/// term is placed at `at`, where there is one.
#[waits]
pub(crate) fn answer_of<'w, 'b>(
    at: Option<Asked>,
    wanted: Wanted,
    world: &'w World<'b>,
) -> Result<ValueId, Refusal> {
    Ok(match wanted {
        // A type met again inside its own layout holds itself by
        // value: it has no size.
        Wanted::Layout(layout) => match ask(layout).await {
            Ok(laid) => laid.id(),
            Err(Refusal::Reason(Reason::AsksItself)) => LaidOut::STUCK.id(),
            Err(refusal) => return Err(refusal),
        },
        // What a hole was told, at the end of its bindings
        // (`holes.rs`, `Solution`).
        Wanted::Hole(cell) => {
            let hole = cell.hole().ok_or(Refusal::Reason(Reason::NoEntry))?;
            lead::<crate::holes::Lead>(hole).await.id()
        }
        Wanted::Kind(site) => ask(crate::KindAt(site)).await?.id(),
        Wanted::Member(fact) => final_value(world.member_fact(fact)).await.id(),
        Wanted::Actions => final_value(world.actions_stated_fact()).await.id(),
        // What the renamer wrote, and what the run paid, is kept where it
        // is written, and is never asked.
        Wanted::Renaming(_) | Wanted::Paid(_) => return Err(Refusal::Reason(Reason::NoEntry)),
        Wanted::Property(property) => {
            let answer = ask(property).await;
            answer
                .map_err(|refusal| match at {
                    Some(at) => world.placed(at, refusal),
                    None => refusal,
                })?
                .id()
        }
    })
}

/// What `call` gives, a computation whose result no rule reads: the
/// words of a fault, written once the rules ended. No rule drives it, so
/// it has no reply and none to ask: none where it would wait for an
/// answer, as where it faults.
pub fn for_words<'w, T, Begin>(begin: Begin) -> Option<T>
where
    Begin: for<'run> FnOnce(Root<'run, 'w>) -> Begun<Result<T, Wrong>> + HoldsNoRegion + 'w,
{
    let kept = Kept::new();
    let carried = Computing::starting();
    let floor = carried.reads;
    let gave = match drive(
        &kept,
        carried,
        luminus_rules::Fuel {
            left: <World<'_> as luminus_rules::Runs>::FUEL,
            spends: <World<'_> as luminus_rules::Runs>::SPENDS,
        },
        begin,
    ) {
        Driven::Done(result, _, _) => result.ok(),
        Driven::Waits(..) | Driven::Spent(_) => None,
    };
    READS.with(|reads| reads.borrow_mut().truncate(floor));
    gave
}
