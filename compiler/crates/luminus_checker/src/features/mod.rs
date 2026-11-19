//! The features: each construct of the language, with its rules for the
//! forms it owns. A rule asks the questions of its parts (`parts`), reads
//! values through evaluation, and answers what its term is.

pub mod block;
pub mod decided;
pub mod functions;
pub mod matches;
pub mod mentions;
pub mod numbers;
pub mod sequences;
pub mod sorts;
pub mod tuples;
pub mod typing;
pub mod variables;

use luminus_rules::Refusal;
use luminus_terms::Term;

use crate::World;
use crate::convert::{Comparison, Converting};
use crate::evaluate::{Budget, Reader};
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
        Reader {
            world: self.world,
            clock: self.asked.clock,
            refinements: self.world.refinements(self.asked.context),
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
        self.reader()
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

    /// The level of a type's type, where it is a sort.
    pub(crate) fn sort_level(self, budget: &mut Budget, type_: Value) -> Result<Level, Refusal> {
        let type_ = self.weak_head(budget, type_)?;
        match self.world.store.node(type_) {
            Node::Sort { level, .. } => Ok(level),
            _ => Err(self.refuse(Wrong::NotAType)),
        }
    }

    /// Whether `found` fits where `expected` is asked, at `context`.
    pub(crate) fn fits(
        self,
        budget: &mut Budget,
        context: Context,
        found: Value,
        expected: Value,
    ) -> Result<(), Refusal> {
        let mut converting = Converting {
            reader: self.reader(),
            needs: Vec::new(),
        };
        let depth = self.world.depth(context);
        match converting.compare(&mut budget.work(), depth, found, expected, Comparison::Fits) {
            Ok(true) => Ok(()),
            Ok(false) => Err(self.refuse(Wrong::Mismatch {
                found: Some(found),
                expected,
            })),
            Err(wrong) => Err(self.refuse(wrong)),
        }
    }

    pub(crate) fn typed(self, type_: Value) -> crate::world::Typed {
        self.world.typed(TypedNode { type_ })
    }
}
