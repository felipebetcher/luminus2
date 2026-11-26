//! The elaborator's core (`scratchpad/kernel-on-machine/design.md`, The
//! elaborator's core): the checker's language, run over a world that holds
//! the checker's and what the elaborator keeps, with the rules of the
//! questions about holes, the rule for `Unify` and the language's equation
//! added to it. It writes nothing a rule of the checker writes.
//!
//! - **The world** (`Elaborating`): the checker's `World`, the statements
//!   of the block with the names of its file and the modules of the run,
//!   and what each hole is, interned by content (`holes.rs`), in a store
//!   that only grows. The checker's rules are listed lifted, each given
//!   the checker's part.
//! - **A hole** is made with what it is, its description, which the
//!   engine keeps beside it: what it stands for, its scope and its type, a
//!   hole made before it. A term mentions it as `Form::Unknown`; the
//!   questions the checker asks of such a term are answered here, with no
//!   effect (`holes.rs`). A hole that stands for a node has an action,
//!   `Elaborate`, which writes the node (`forms`).
//! - **Unification** is the function of the action `Unify` and the
//!   language's equation of two values of one hole, `Solution` for
//!   `Solved` (`unify.rs`): what a pair needs is read over the
//!   checker's values (`rename.rs`, `unification`), and the function
//!   fills holes, prunes, and waits.
//! - **A block** is the question `ElaborateBlock` (`block.rs`), which
//!   posts an action for each member, `ElaborateMember`: a type hole and a
//!   body hole, declared then defined, all members at once in the block's
//!   own work; a member that goes wrong refuses the block, and each error
//!   of its explanation is said from the conflict it met (`faults.rs`).

#![feature(coroutines, coroutine_clone)]

mod attributes;
mod block;
mod blocked;
mod cases;
mod closure;
mod decided;
mod facts_applied;
mod faults;
mod forms;
mod frame;
mod holes;
mod hypothesis;
mod marks;
mod measure;
mod one_value;
mod paths;
mod proposed;
mod readable;
mod rename;
mod runs;
mod said;
mod stated;
mod table;
mod termination;
mod tokens;
mod unify;
mod views;

use luminus_checker::{Blocks, Conversion, Solved, Typing, UnknownForm, World};
use luminus_names::{Names, Program};
use luminus_rules::{Kept, Refusal, Rules, Runs};
use luminus_structures::Interned;
use luminus_syntax::Statement;

pub use crate::block::block_question;
pub use crate::forms::NodeForm;
pub use crate::frame::{Frame, Laid, Laying};
pub use crate::holes::{Elaborate, HoleDescription, Reading, Stands};
pub use crate::measure::{CoreSaid, Measured, Unadmitted, measure};
pub use crate::paths::{Bound, Misnamed, Spot, bound};
pub use crate::said::{code_of, elaborate};

/// What the elaborator's rules share: the checker's world, the syntax of
/// the block, and what each hole is, by content.
pub struct Elaborating<'b> {
    world: World<'b>,
    syntax: Syntax<'b>,
    /// What each hole is, as its maker said: its description, interned
    /// (`holes.rs`).
    described: Interned<HoleDescription>,
    /// What each type hole names, interned (`Stands::TypeOf`).
    stands: Interned<Stands>,
    /// The parameters of lambdas that are patterns, each with the level of
    /// its binder (`Reading::Patterned`).
    patterned: Interned<Box<[(u32, luminus_syntax::Node)]>>,
    /// The loops whose bodies are read, the ends of the parts read as
    /// ends, and the names each writes (`Reading::End`, `forms/joins.rs`).
    loopings: Interned<holes::Looping>,
    ends: Interned<holes::Ends>,
    written: Interned<Box<[luminus_syntax::Token]>>,
    /// The names of the variables of the scopes of holes (`forms`).
    locals: Interned<Box<[holes::Local]>>,
    /// What each prune keeps (`rename.rs`).
    prunings: Interned<rename::Pruning>,
    /// What each value was written as in a walk of the renamer, and how
    /// many walks were begun (`rename.rs`, `Renamings`).
    renamings: rename::Renamings,
    /// The hole each `Elaborate` writes the node of, the node's place, and
    /// the member whose work it is (`holes.rs`).
    elaborations: Interned<(
        luminus_rules::DecidedHole,
        luminus_terms::SourcePlace,
        luminus_terms::Member,
    )>,
    /// What each member's work read (`block.rs`).
    members_read: Interned<block::MemberRead>,
    /// What each default carries: the scope of its call, the callee's
    /// binders and the arguments up to its hole (`forms/entries.rs`).
    defaults: Interned<forms::entries::Defaulting>,
    /// What each kind found reads: the scope of a function type, the
    /// function type, and its kind hole (`forms/functions.rs`).
    kinds: Interned<(
        luminus_checker::Scope,
        luminus_terms::Term,
        luminus_rules::DecidedHole,
    )>,
    /// What each `Give` carries (`holes.rs`).
    givings: Interned<holes::Giving>,
    /// What each `Say` carries: a node's hole and the type its question
    /// says (`holes.rs`).
    sayings: Interned<holes::Saying>,
    /// What each item of the table of instances carries (`table.rs`).
    table_items: Interned<table::TableItem>,
    /// What each request of the search for tokens carries (`tokens.rs`).
    requests: Interned<tokens::Request>,
    /// What each default of a term carries: its scope, the term and its
    /// default (`forms/roles.rs`).
    term_defaults: Interned<forms::roles::TermDefault>,
    /// What each goal no decider proved carries: its hole and why
    /// (`decided.rs`, `NotProved`).
    unproved: Interned<decided::Unproved>,
    /// What each node written as its form wrote it carries: its hole, its
    /// scope and the term (`forms/mod.rs`, `AsWritten`).
    meetings: Interned<forms::Meeting>,
    /// The lists the block's members go down by, as its try found them
    /// (`block.rs`, `ListsFound`).
    lists: Interned<block::Lists>,
    /// The trait and the former of each slot an instance of the block is
    /// at (`block.rs`, `InstanceFound`).
    instance_slots: Interned<(luminus_checker::Global, luminus_checker::Global)>,
    /// Where the block's members hold what may not end, as its try found
    /// it (`block.rs`, `HoldsFound`).
    holds: Interned<Box<[luminus_checker::HoldTold]>>,
    /// Where each term a member's body was written as stands in the
    /// source (`block.rs`, `Placings`).
    placings: Interned<block::Placings>,
    /// How the block's declared functions cross to C (`block.rs`,
    /// `SymbolsFound`).
    symbols: Interned<block::Symbols>,
}

/// The statements of the block in work: the statements of its file, and
/// the frame of the block, which says the statement and the kind of each
/// member (`frame.rs`); and what a name of the block stands for, which
/// reads only the syntax and the modules: the names of its file, given
/// by the blocks before it, and the modules of the run. Each is complete
/// before the run, and is read by lookups.
#[derive(Clone, Copy)]
pub struct Syntax<'b> {
    pub statements: &'b [Statement<'b>],
    pub frame: &'b Frame,
    pub names: &'b Names,
    pub program: &'b Program,
}

impl<'b> Elaborating<'b> {
    /// The world of a block whose terms the elaborator writes as its try
    /// runs: `world` is made by `World::in_work`.
    pub fn new(world: World<'b>, syntax: Syntax<'b>) -> Elaborating<'b> {
        Elaborating {
            world,
            syntax,
            described: Interned::new(),
            stands: Interned::new(),
            patterned: Interned::new(),
            loopings: Interned::new(),
            ends: Interned::new(),
            written: Interned::new(),
            locals: Interned::new(),
            prunings: Interned::new(),
            renamings: rename::Renamings::default(),
            elaborations: Interned::new(),
            defaults: Interned::new(),
            term_defaults: Interned::new(),
            unproved: Interned::new(),
            meetings: Interned::new(),
            instance_slots: Interned::new(),
            table_items: Interned::new(),
            requests: Interned::new(),
            givings: Interned::new(),
            sayings: Interned::new(),
            kinds: Interned::new(),
            members_read: Interned::new(),
            lists: Interned::new(),
            holds: Interned::new(),
            placings: Interned::new(),
            symbols: Interned::new(),
        }
    }

    pub fn world(&self) -> &World<'b> {
        &self.world
    }

    /// The checker's world, once no machine reads it: what reads a
    /// memo of it whole (`World::stated_mentions`).
    pub fn world_mut(&mut self) -> &mut World<'b> {
        &mut self.world
    }

    /// The syntax of the block in work.
    pub fn syntax(&self) -> Syntax<'b> {
        self.syntax
    }

    /// What a hole is, as its maker said, by its description: what a
    /// machine that ran the core gives of a hole
    /// (`luminus_machine::Machine::description`).
    pub fn described(
        &self,
        description: luminus_structures::Handle<HoleDescription>,
    ) -> HoleDescription {
        *self.described.get(description)
    }
}

impl<'b> AsRef<World<'b>> for Elaborating<'b> {
    fn as_ref(&self) -> &World<'b> {
        &self.world
    }
}

impl AsRef<Kept> for Elaborating<'_> {
    fn as_ref(&self) -> &Kept {
        self.world.as_ref()
    }
}

// Where the content of each kind of handle is, for the order by
// structure: the elaboration's own stores, and the checker's world for
// the rest.
luminus_rules::contents!(Elaborating<'_>:
    described, stands, patterned, loopings, ends, written, locals, prunings, elaborations, members_read, defaults, kinds, givings, sayings, table_items, requests, term_defaults, unproved, meetings, lists, instance_slots, holds, placings, symbols;
    within: world
);

/// The runs of the elaborator's rules are those of the checker's: the
/// rules of the core run the checker's computations, which read what the
/// run carries.
impl<'b> Runs for Elaborating<'b> {
    type State = <World<'b> as Runs>::State;
    const SPENDS: luminus_rules::Spends = <World<'b> as Runs>::SPENDS;
    const FUEL: u64 = <World<'b> as Runs>::FUEL;

    fn kept(&self) -> &Kept {
        self.world.kept()
    }

    fn stores(&self) -> &dyn luminus_rules::Stores {
        self
    }

    fn starting(&self) -> Self::State {
        self.world.starting()
    }

    fn paused(&self, state: &mut Self::State) {
        self.world.paused(state);
    }

    fn taken_up(&self, state: &mut Self::State) {
        self.world.taken_up(state);
    }

    fn ended(&self, state: Self::State, spent: u64) {
        self.world.ended(state, spent);
    }

    fn spent(&self, state: Self::State) -> Refusal {
        self.world.spent(state)
    }

    /// A refused block's error, read off a root of its explanation
    /// (`faults.rs`).
    fn fault(&self, conflict: luminus_rules::Conflict<'_>) -> Refusal {
        faults::refusal_of(self, conflict)
    }

    fn write_place(&self, place: luminus_rules::Place, out: &mut String) {
        Elaborating::write_place(self, place, out);
    }

    fn write_refusal(&self, refusal: Refusal, out: &mut String) {
        Elaborating::write_refusal(self, refusal, out);
    }
}

/// The checker's language, lifted, then the elaborator's own rules: the
/// questions of a term that is a hole, `Unify`, the block and its members,
/// the equation of two values of one hole, and the forms.
pub fn language<'w, 'b: 'w>() -> impl Rules<'w, Elaborating<'b>> {
    forms::listed(core())
}

/// The language with no rule for a form of the syntax.
pub(crate) fn core<'w, 'b: 'w>() -> impl Rules<'w, Elaborating<'b>> {
    let elaborating = luminus_checker::language()
        .lifted::<Elaborating<'b>>()
        .feature::<Typing, _>(|typing| {
            typing
                .answer_for::<UnknownForm, _, _, _>(holes::infer_hole)
                .answer_for::<UnknownForm, _, _, _>(holes::check_hole)
                .answer_for::<UnknownForm, _, _, _>(holes::count_hole)
                .answer(forms::functions::kind_at)
        })
        .feature::<Conversion, _>(|conversion| conversion.perform(unify::unify))
        .feature::<Blocks, _>(|blocks| blocks.block(block::elaborate_block));
    elaborating
        .fact::<block::KindFound>()
        .fact::<block::ListsFound>()
        .fact::<block::HoldsFound>()
        .fact::<block::InstanceFound>()
        .fact::<block::MemberPlaced>()
        .fact::<block::SymbolsFound>()
        .equation::<Solved, _, _>(unify::equate)
        .description::<holes::DescribedDecided>()
        .description::<luminus_checker::KindSiteDescribed>()
        .choose(unify::taught)
        .choose(holes::say_value)
        .perform(holes::give)
        .perform(holes::say)
        .perform(block::elaborate_member)
}

#[cfg(test)]
mod tests;
