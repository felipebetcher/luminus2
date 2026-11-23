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
//!   hole made before it. A term
//!   mentions it as `Form::Unknown`; the questions the checker asks of
//!   such a term are answered here (`holes.rs`).
//! - **Unification** is the rule for `Unify` and the equation `Equate`
//!   (`unify.rs`): the checker reads what a pair needs
//!   (`luminus_checker::unification`), and the rule tells holes, makes the
//!   holes a prune asks for, and waits.
//! - **A block** is the question `ElaborateBlock` (`block.rs`): a type
//!   hole and a body hole for each member, each member a task of the
//!   try's own, declared then defined, each in an attempt of its own, all
//!   members at once; a member that fails is run again in the order of the
//!   source, which names its fault.

#![feature(coroutines, coroutine_clone)]

mod block;
mod forms;
mod frame;
mod holes;
mod measure;
mod unify;

use luminus_checker::{Blocks, Conversion, Typing, UnknownForm, World};
use luminus_elaborator::{Names, Program};
use luminus_rules::{Cell, Kept, Refusal, Rules, Runs};
use luminus_structures::{Filled, Interned};
use luminus_syntax::Statement;

pub use crate::block::block_question;
pub use crate::forms::NodeForm;
pub use crate::frame::{Frame, Laid, Laying};
pub use crate::holes::{Hole, NodeTerm, Reading, Stands, Written};
pub use crate::measure::{CoreSaid, Measured, measure};
pub use crate::unify::Equate;

/// What the elaborator's rules share: the checker's world, the syntax of
/// the block, and what each hole is, by content.
pub struct Elaborating<'b> {
    world: World<'b>,
    syntax: Syntax<'b>,
    /// What each hole is, as its maker said: its description, interned
    /// (`holes.rs`).
    described: Interned<Hole>,
    /// What each type hole names, interned (`Stands::TypeOf`).
    stands: Interned<Stands>,
    /// What each `Again` reads again.
    agains: Interned<(luminus_checker::Unify, Cell, Box<[Cell]>)>,
    /// What the members' verdicts hold (`block.rs`).
    verdicts: Interned<Option<luminus_rules::Refusal>>,
    /// The names of the variables of the scopes of holes (`forms`).
    locals: Interned<Box<[Option<luminus_syntax::Token>]>>,
    /// What each `Equate` equates, and of which hole (`unify.rs`).
    equations: Interned<(Cell, luminus_checker::Solved, luminus_checker::Solved)>,
    /// What each `NodeTerm` asks (`holes.rs`).
    node_terms: Interned<(Cell, Hole, Option<luminus_checker::Value>)>,
    /// What each member's body fact was told, for the measure to freeze.
    frozen: Filled<luminus_terms::Member, luminus_terms::Declaration>,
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
            agains: Interned::new(),
            verdicts: Interned::new(),
            locals: Interned::new(),
            equations: Interned::new(),
            node_terms: Interned::new(),
            frozen: Filled::new(),
        }
    }

    pub fn world(&self) -> &World<'b> {
        &self.world
    }

    /// A refusal of a rule for a node: placed at the node of the
    /// innermost hole whose question sees it (`holes.rs`).
    pub(crate) fn node_fault(&self, wrong: luminus_checker::Wrong) -> luminus_rules::Refusal {
        self.world.block_refusal(wrong)
    }

    /// What `member`'s body fact was told, where it was.
    pub fn frozen(&self, member: luminus_terms::Member) -> Option<luminus_terms::Declaration> {
        self.frozen.get(&member)
    }

    /// The syntax of the block in work.
    pub fn syntax(&self) -> Syntax<'b> {
        self.syntax
    }

    /// What a hole is, as its maker said, by its description: what a
    /// machine that ran the core gives of a hole
    /// (`luminus_machine::Machine::description`).
    pub fn described(&self, description: luminus_rules::ValueId) -> Hole {
        *self
            .described
            .get(<luminus_structures::Handle<Hole> as luminus_rules::Value>::of(description))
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

/// The runs of the elaborator's rules are those of the checker's: the
/// rules of the core run the checker's computations, which read what the
/// run carries.
impl<'b> Runs for Elaborating<'b> {
    type State = <World<'b> as Runs>::State;

    fn kept(&self) -> &Kept {
        self.world.kept()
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
}

/// The checker's language, lifted, then the elaborator's own rules: the
/// questions of a term that is a hole, `Unify`, `Prune`, the block, and the
/// equation of two values of one hole.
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
        })
        .feature::<Conversion, _>(|conversion| conversion.answer(unify::unify).answer(unify::prune))
        .answer(unify::again)
        .feature::<Blocks, _>(|blocks| blocks.block(block::elaborate_block));
    elaborating
        .fact::<block::Verdict>()
        .equation::<Equate>()
        .perform(unify::equate)
        .perform(block::elaborate_member)
}

#[cfg(test)]
mod tests;
