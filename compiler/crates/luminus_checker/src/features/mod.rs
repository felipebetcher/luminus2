//! The features: each construct of the language, with its rules for the
//! forms it owns. A rule asks the questions of its parts (`parts`), reads
//! values through evaluation, and answers what its term is.

pub mod actions;
pub mod block;
pub mod casts;
pub mod constants;
pub mod copies;
pub mod decided;
pub mod declarations;
pub mod functions;
pub mod held;
pub mod instances;
pub mod known;
pub mod levels;
pub mod matches;
pub mod memory;
pub mod mentions;
pub mod numbers;
pub mod properties;
pub mod sequences;
pub mod sorts;
pub mod termination;
pub mod tuples;
pub mod typing;
pub mod uses;
pub mod variables;

use luminus_rules::Refusal;
use luminus_terms::Term;

use crate::World;
use crate::convert::{Comparison, Converting};
use crate::evaluate::{Budget, Reader};
use crate::features::held::Held;
use crate::features::levels::{Compared, Needed};
use crate::features::termination::Reaching;
use crate::features::uses::Uses;
use crate::values::{Instance, Level, Node, Source, Value};
use crate::world::{Asked, Context, TypedNode, Wrong};

/// What a rule reads of its question: the world, and the question.
#[derive(Clone, Copy)]
pub(crate) struct Here<'w, 'b> {
    pub(crate) world: &'w World<'b>,
    pub(crate) asked: Asked,
}

impl<'w, 'b> Here<'w, 'b> {
    pub(crate) fn new(world: &'w World<'b>, asked: Asked) -> Here<'w, 'b> {
        Here { world, asked }
    }

    pub(crate) fn reader(self) -> Reader<'w, 'b> {
        self.reader_in(self.asked.context)
    }

    /// What a computation reads at this question's clock, in `context`.
    pub(crate) fn reader_in(self, context: Context) -> Reader<'w, 'b> {
        Reader {
            world: self.world,
            clock: self.asked.clock,
            refinements: self.world.refinements(context),
            context,
            depth: self.world.depth(context),
        }
    }

    pub(crate) fn refuse(self, wrong: Wrong) -> Refusal {
        self.world.fault(self.asked, wrong)
    }

    /// The question about `term`, a part of this one, in `context`.
    pub(crate) fn part(self, term: Term, context: Context, expected: Option<Value>) -> Asked {
        Asked {
            term,
            context,
            expected,
            ..self.asked
        }
    }

    /// The value of `term`, a term of the block in work read in
    /// `context`.
    pub(crate) fn evaluate(
        self,
        budget: &mut Budget,
        context: Context,
        term: Term,
    ) -> Result<Value, Refusal> {
        let environment = self.world.environment(context);
        self.reader_in(context)
            .evaluate(
                &mut budget.work(),
                Source::Work,
                Instance::OWN,
                environment,
                term,
            )
            .map_err(|wrong| self.refuse(wrong))
    }

    /// The weak head of `value`.
    pub(crate) fn weak_head(self, budget: &mut Budget, value: Value) -> Result<Value, Refusal> {
        self.reader()
            .weak_head(&mut budget.work(), value)
            .map_err(|wrong| self.refuse(wrong))
    }

    /// The type a value of `type_` is read as: its weak head, an `Equal`
    /// read as what it stands for (`equality.rs`).
    pub(crate) fn read_type(self, budget: &mut Budget, type_: Value) -> Result<Value, Refusal> {
        self.reader()
            .read_type(&mut budget.work(), type_)
            .map_err(|wrong| self.refuse(wrong))
    }

    /// The level of a type's type, where it is a sort.
    pub(crate) fn sort_level(self, budget: &mut Budget, type_: Value) -> Result<Level, Refusal> {
        let type_ = self.weak_head(budget, type_)?;
        match self.world.store.node(type_) {
            Node::Sort { level, .. } => Ok(level),
            _ => Err(self.refuse(Wrong::NotAType)),
        }
    }

    /// Whether `found` fits where `expected` is asked, at `context`, and
    /// the facts about levels it needs.
    pub(crate) fn fits(
        self,
        budget: &mut Budget,
        context: Context,
        found: Value,
        expected: Value,
    ) -> Result<Needed, Refusal> {
        self.compared(budget, context, (found, expected), Comparison::Fits)
    }

    /// Whether `found` is `expected`, at `context`, and the facts about
    /// levels it needs.
    pub(crate) fn same(
        self,
        budget: &mut Budget,
        context: Context,
        found: Value,
        expected: Value,
    ) -> Result<Needed, Refusal> {
        self.compared(budget, context, (found, expected), Comparison::Same)
    }

    fn compared(
        self,
        budget: &mut Budget,
        context: Context,
        (found, expected): (Value, Value),
        comparison: Comparison,
    ) -> Result<Needed, Refusal> {
        let mut converting = Converting::new(self.reader_in(context));
        let depth = self.world.depth(context);
        let mut work = budget.work();
        let same = converting.compare(&mut work, depth, found, expected, comparison);
        // A comparison that failed where it read an answer not given yet
        // is made again once it is (`answers.rs`).
        if !matches!(same, Ok(true) | Err(Wrong::Bound)) && !work.wanted().is_empty() {
            let compared = Compared {
                context,
                found,
                expected,
                comparison,
            };
            return Ok(self.world.compared_later(self.asked, compared));
        }
        match same {
            Ok(true) => Ok(self.world.needed(self.asked, converting.needs())),
            Ok(false) => Err(self.refuse(Wrong::Mismatch {
                found: Some(found),
                expected,
            })),
            Err(wrong) => Err(self.refuse(wrong)),
        }
    }

    pub(crate) fn typed(self, type_: Value) -> crate::world::Typed {
        self.typed_reaching(type_, Reaching::default())
    }

    /// The answer of type `type_` that carries what its parts reached.
    pub(crate) fn typed_reaching(self, type_: Value, reaching: Reaching) -> crate::world::Typed {
        self.typed_holding(type_, reaching, Held::default())
    }

    /// The answer of type `type_` that carries what its parts reached,
    /// whose value holds `held`.
    pub(crate) fn typed_holding(
        self,
        type_: Value,
        reaching: Reaching,
        held: Held,
    ) -> crate::world::Typed {
        self.typed_counted(type_, reaching, held, Uses::default())
    }

    /// The answer of type `type_` that carries what its parts reached,
    /// whose value holds `held`, and what it used (`uses.rs`).
    pub(crate) fn typed_counted(
        self,
        type_: Value,
        reaching: Reaching,
        held: Held,
        uses: Uses,
    ) -> crate::world::Typed {
        // A type runs nothing (rule 1 of Rules): what it mentions gives
        // no reason to be an action, and is no variable of the program
        // (`actions.rs`).
        let reached = match self.world.store.node(type_) {
            Node::Sort { .. } => self.world.erased(reaching.reached()),
            _ => reaching.reached(),
        };
        self.world.typed(TypedNode {
            type_,
            reached,
            held,
            uses,
        })
    }

    /// The level of the sort the type `typed` is of: a type holds nothing
    /// that may not end (`features/termination.rs`), and no call that is
    /// no term (`features/actions.rs`).
    pub(crate) fn type_level(
        self,
        budget: &mut Budget,
        typed: crate::world::Typed,
    ) -> Result<Level, Refusal> {
        self.ends_here(self.world.standing(typed))?;
        self.runs_nothing(self.world.answer(typed).reached)?;
        self.sort_level(budget, self.world.answer(typed).type_)
    }
}
