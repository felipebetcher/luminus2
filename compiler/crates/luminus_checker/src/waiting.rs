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
//! would wait for an answer, or read content that only the engine lends
//! (`luminus_rules::engine::Content`), the run is dropped, and the words
//! say nothing of what it would have given.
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
//! answers it read since it was taken up written out, after those it
//! saved before, in O(1) amortized each. Space: the replies of each run,
//! the answers each run read, the answers each kept value read.

use std::cell::RefCell;

use luminus_rules::{
    Begun, Datum, Driven, Erased, HoldsNoRegion, Refusal, Root, Single, ask, drive, final_value,
    head, waits,
};
use luminus_structures::{Array, Dictionary, Handle, Kept};

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::OfType;
use crate::layout::Laying;
use crate::world::{Asked, Wrong};

/// A question a computation reads the answer of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Wanted {
    Layout(Laying),
    Property(OfType),
    /// What a hole stands for, once it is told (`holes.rs`).
    Hole(luminus_rules::Hole),
    /// The kind at a site of the block (`KindAt`).
    Kind(luminus_rules::Name),
    /// A fact of a member of the block in work (`member_facts.rs`).
    Member(crate::member_facts::MemberFact),
    /// Which members of the elaborator's block are actions, as its try
    /// states them (`features/actions.rs`).
    Actions,
}

/// The questions a kept value read, each once, in the order it read them,
/// each with the answer it read. A hole is told in the space of an
/// attempt, and another attempt may tell it another term, while the
/// store of values is shared by every attempt: a reader takes a kept
/// value only where it reads the same answers (`Reader::reread`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Reads(pub(crate) Option<Handle<Box<[Answered]>>>);

/// A question read, with the answer it was read to have.
pub(crate) type Answered = (Wanted, Erased);

/// What a run carries (`luminus_rules::Run::state`): the replies it
/// received, what the elaborator's renamer wrote in its walks, where a
/// refusal of a property is placed, the question it waits for, and the
/// reads it made: those before it was last taken up, saved, then those
/// since, in `READS` from where `reads` says. It is saved with the run
/// where it waits.
#[derive(Clone, Copy, Debug)]
pub struct Computing {
    replies: Dictionary<Wanted, Erased>,
    /// What the elaborator's renamer wrote of a value in a walk
    /// (`Renaming`): kept in the run's state as a reply is, so a copy of a
    /// paused run keeps what it found, and what another copy found after
    /// it is not read.
    renamings: Dictionary<Renaming, Erased>,
    /// The question of the rule the run answers, once it reads it
    /// (`Here::in_run`).
    pub(crate) at: Option<Asked>,
    waits_on: Option<Wanted>,
    /// Where the reads since the run was taken up start in `READS`.
    reads: usize,
    /// The reads before it was last taken up, in order. Each wait adds
    /// those since, to the array the run made last, in place.
    saved: Array<Wanted>,
}

impl Computing {
    /// A run that has received nothing, its reads from where `READS`
    /// stands.
    fn starting() -> Computing {
        Computing {
            replies: Dictionary::new(),
            renamings: Dictionary::new(),
            at: None,
            waits_on: None,
            reads: reads_now(),
            saved: Array::new(),
        }
    }
}

/// A value met in a walk of the elaborator's renamer (`luminus_elaboration`,
/// `rename.rs`): the handle of what names it there, the walk, the value
/// and the binders inside the solution it stands under, which the
/// elaborator interns.
pub type Renaming = Erased;

impl World<'_> {
    /// What the run in work wrote of `key`, where it wrote it.
    pub fn renaming_kept(
        &self,
        region: luminus_rules::Region<'_>,
        key: Renaming,
    ) -> Option<Erased> {
        region.state(|computing: &mut Computing| computing.renamings.get(&key, &self.kept))
    }

    /// That the run in work wrote `renamed` of `key`.
    pub fn renaming_keep(&self, region: luminus_rules::Region<'_>, key: Renaming, renamed: Erased) {
        region.state(|computing: &mut Computing| {
            computing.renamings = computing.renamings.insert(key, renamed, self);
        });
    }
}

// Where the content of each kind of handle is, for the order by
// structure: every store of the world, and the local stores a source
// names (`sources.rs`).
luminus_rules::contents!(World<'_>:
    told_members, store.nodes, store.environments, store.lists, store.spines, store.levels, store.instances, store.held, store.refinements, store.statements, store.magnitudes, store.families, store.reads, contexts, asked, compared, unifies, solutions, heads, scopes, typed, logs, counts, events, placements, binders, orders, mentions, stood, declarings, elaborations, members_said, reached, held, uses, paths, faults, import_ways, told_sets, member_sets, level_atoms, bindings, action_sets, call_sets, join_call_sets, hold_sets, statements, tables, prototypes, layouts.asked, layouts.laid, layouts.inside, properties.asked, properties.standing, properties.fitting, properties.inside, properties.matching, properties.proofs, properties.bounds, kind_sites_made;
    local: crate::sources::InWork = in_work, crate::sources::Grown = grown,
    crate::sources::TheBlock = block, crate::sources::TheGrowing = store.written
);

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

    fn stores(&self) -> &dyn luminus_rules::Stores {
        self
    }

    fn starting(&self) -> Computing {
        Computing::starting()
    }

    fn paused(&self, state: &mut Computing) {
        state.saved = READS.with(|reads| {
            let mut reads = reads.borrow_mut();
            let saved = state
                .saved
                .extended(reads[state.reads..].iter().copied(), self);
            reads.truncate(state.reads);
            saved
        });
    }

    fn taken_up(&self, state: &mut Computing) {
        state.reads = reads_now();
    }

    fn ended(&self, state: Computing, spent: u64) {
        READS.with(|reads| reads.borrow_mut().truncate(state.reads));
        MOST_SPENT.with(|most| most.set(most.get().max(spent)));
    }

    /// The fault a refusal carries, described (`describe.rs`).
    fn write_refusal(&self, refusal: luminus_rules::Refusal, out: &mut String) {
        match self.fault_of(refusal) {
            Some(fault) => out.push_str(&self.describe(fault)),
            None => out.push_str(match refusal {
                luminus_rules::Refusal::TakenBack(_) => "taken back",
                luminus_rules::Refusal::Data(_) => "refused with data no fault holds",
            }),
        }
    }

    /// A refused block's error: the refusal a requirement or the
    /// language's equation met, as its rule gave it.
    fn fault(&self, conflict: luminus_rules::Conflict<'_>) -> Refusal {
        match conflict.met {
            luminus_rules::Met::Unmet {
                given: Err(refusal),
                ..
            }
            | luminus_rules::Met::Unequal {
                refused: Some(refusal),
                ..
            } => refusal,
            _ => self.block_fault(None, Wrong::Malformed),
        }
    }

    fn spent(&self, state: Computing) -> Refusal {
        match state.at {
            Some(at) => self.fault(at, Wrong::Bound),
            None => self.block_fault(None, Wrong::Bound),
        }
    }
}

std::thread_local! {
    /// The answers the runs of computations on this thread read since
    /// each was taken up, in order, each run's from where its state says
    /// (`Computing::reads`): with what it saved before, what a value kept
    /// for every rule records it read. A run owns their top while it
    /// works, and leaves them as it found them; the run adds them to what
    /// it saved where it waits (`Runs::paused`).
    static READS: RefCell<Vec<Wanted>> = const { RefCell::new(Vec::new()) };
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
    pub(crate) fn read_mark(self) -> usize {
        let (floor, saved) = self
            .region
            .state(|computing: &mut Computing| (computing.reads, computing.saved));
        saved.len() + reads_now() - floor
    }

    /// The questions the run read since `mark`, each once, in the order
    /// read, each with the answer the run holds: every question read is
    /// one it holds a reply to.
    pub(crate) fn read_since(self, mark: usize) -> Reads {
        let world = self.world;
        let (floor, saved, replies) = self.region.state(|computing: &mut Computing| {
            (computing.reads, computing.saved, computing.replies)
        });
        let saved = saved.read(&world.kept);
        let mut first: Vec<Answered> = Vec::new();
        READS.with(|reads| {
            let reads = reads.borrow();
            let before = saved.get(mark..).unwrap_or_default();
            let since = &reads[floor + mark.saturating_sub(saved.len())..];
            for &wanted in before.iter().chain(since) {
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
    pub(crate) fn held<X: Datum>(self, wanted: Wanted) -> Option<X> {
        let world = self.world;
        let held = self
            .region
            .state(|computing: &mut Computing| computing.replies.get(&wanted, &world.kept))?;
        READS.with(|reads| reads.borrow_mut().push(wanted));
        Some(read_as(held))
    }

    /// The answer of `wanted`, in a run: as the rule received it, or, where
    /// it holds no reply to it, asked, and waited for in place. A refusal
    /// of it is the rule's (`Wrong::Refused`).
    #[waits]
    pub(crate) fn reply<X: Datum>(self, wanted: Wanted) -> Result<X, Wrong> {
        Ok(read_as(self.world.reply(self.region, wanted).await?))
    }

    /// Reads again, in a run, the questions a kept value read, each as
    /// `reply` reads it, up to the first whose answer is not the one the
    /// value read: whether the value is the run's.
    #[waits]
    pub(crate) fn reread(self, reads: Reads) -> Result<bool, Wrong> {
        let read = self.world.store.reads_of(reads);
        for index in 0..read.len() {
            let (wanted, answer) = read[index];
            if self.world.reply(self.region, wanted).await? != answer {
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
    ) -> Result<Erased, Wrong> {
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
) -> Result<Erased, Refusal> {
    Ok(match wanted {
        Wanted::Layout(layout) => Erased::of(ask(layout).await?),
        // The hole's imitation: its class's head over a hole for each
        // part, the same in every order (`holes.rs`, `SolutionNode`).
        Wanted::Hole(hole) => Erased::of(head::<crate::holes::Solved>(hole).await),
        Wanted::Kind(site) => Erased::of(ask(crate::KindAt(site)).await?),
        Wanted::Member(fact) => {
            let Single(told) = final_value(world.member_fact(fact)).await;
            Erased::of(told)
        }
        Wanted::Actions => {
            let Single(stated) = final_value(world.actions_stated_fact()).await;
            Erased::of(stated)
        }
        Wanted::Property(property) => {
            let answer = ask(property).await;
            Erased::of(answer.map_err(|refusal| match at {
                Some(at) => world.placed(at, refusal),
                None => refusal,
            })?)
        }
    })
}

/// A reply read as the answer its question gives: each `Wanted` is
/// answered by one type, which its reader names.
pub(crate) fn read_as<X: Datum>(reply: Erased) -> X {
    reply
        .read()
        .expect("a reply is read as the type its question answers")
}

/// What `call` gives, a computation whose result no rule reads: the
/// words of a fault, written once the rules ended. No rule drives it, so
/// it has no reply and none to ask: none where it would wait for an
/// answer, as where it faults.
pub fn for_words<'w, T, Begin>(begin: Begin) -> Option<T>
where
    Begin: for<'run> FnOnce(Root<'run, 'w>) -> Begun<Result<T, Wrong>> + HoldsNoRegion + 'w,
{
    let carried = Computing::starting();
    let floor = carried.reads;
    let gave = match drive(
        carried,
        luminus_rules::Fuel {
            left: <World<'_> as luminus_rules::Runs>::FUEL,
            spends: <World<'_> as luminus_rules::Runs>::SPENDS,
        },
        begin,
    ) {
        Driven::Done(result, _, _) => result.ok(),
        Driven::Waits(..) | Driven::Spent(_) | Driven::Unlent(_) => None,
    };
    READS.with(|reads| reads.borrow_mut().truncate(floor));
    gave
}
