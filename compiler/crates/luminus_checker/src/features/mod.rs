//! The features: each construct of the language, with its rules for the
//! forms it owns. A rule asks the questions of its parts (`parts`), reads
//! values through evaluation, and answers what its term is.

pub mod actions;
pub mod answers;
pub mod block;
pub mod casts;
pub mod constants;
pub mod conversion;
pub mod copies;
pub mod cut;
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

use luminus_rules::{Refusal, rule};
use luminus_terms::Term;

use crate::World;
use crate::evaluate::{Budget, Reader};
use crate::values::{Instance, Level, Node, Source, Value};
use crate::waiting::{ask_wanted, head_answered};
use crate::world::{Asked, Context, Wrong};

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
}

/// How a head is read: as it is, or as the type a value of it is read as.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Head {
    Weak,
    Type,
}

/// The weak head of `value` where `asked` reads, or the type a value of
/// it is read as (`Reader::read_type`): where the reading stops for an
/// answer not given yet, the answer is asked and the reading goes on
/// from where it stopped (`waiting.rs`), so a head read so is the one
/// every answer gives.
#[rule]
pub(crate) fn head_of<'b>(
    asked: Asked,
    (value, head): (Value, Head),
    world: &World<'b>,
) -> Result<Value, Refusal> {
    let here = Here::new(world, asked);
    if head == Head::Weak {
        return head_answered(Some(asked), here.reader().under(value), world)
            .await?
            .map_err(|wrong| here.refuse(wrong));
    }
    let mut budget = Budget::new();
    let mut value = value;
    loop {
        let (read, wanted) = {
            let mut work = budget.work();
            let read = here.reader().read_type(&mut work, value);
            (read, work.wanted().to_vec())
        };
        if wanted.is_empty() || read == Err(Wrong::Bound) {
            return read.map_err(|wrong| here.refuse(wrong));
        }
        // A type read is read again from where it stopped.
        if let Ok(read) = read {
            value = read;
        }
        ask_wanted(Some(asked), wanted, world).await?;
    }
}
