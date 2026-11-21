//! The features: each construct of the language, with its rules for the
//! forms it owns. A rule asks the questions of its parts, reads values
//! through evaluation, and answers what its term is.
//!
//! **A feature talks to another by asking its questions.** From another
//! feature it names its types, the questions and the words they are
//! written in, and the methods of the world that make one of its
//! questions; never one of its functions, which would run that feature's
//! rule inside its own, unshared and unseen by the engine. What reads
//! values and contexts alone is the crate's, beside evaluation
//! (`compile_time.rs`, `propositions.rs`, `world.rs`). The modules made
//! to be shared are named freely: this one (what a rule reads of its
//! question, a property asked where a term needs it), `answers.rs` (what
//! an answer carries, and the joint of the analyses), `conversion.rs`
//! (how a rule compares) and `taking_apart.rs` (taking a value apart).
//! The analyses (`uses.rs`, `termination/`, `actions.rs`) take their share
//! of every part through `answers.rs`, and `block.rs` checks each member
//! against what they carried up: their functions run there alone. The
//! structure test of the CLI holds this (`a_feature_asks_another_and_runs_none_of_its_functions`).

pub mod actions;
pub mod answers;
pub mod block;
pub mod casts;
pub mod constants;
pub mod conversion;
pub mod copies;
pub mod decided;
pub mod declarations;
pub mod functions;
pub mod known;
pub mod levels;
pub mod matches;
pub mod memory;
pub mod mentions;
pub mod numbers;
pub mod properties;
pub mod sequences;
pub mod sorts;
pub mod taking_apart;
pub mod termination;
pub mod tuples;
pub mod typing;
pub mod uses;
pub mod variables;

use luminus_rules::{Refusal, ask, rule};
use luminus_terms::Term;

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::Property;
use crate::values::{Instance, Level, Node, Source, Value};
use crate::waiting::{Budget, Work, settled};
use crate::world::{Asked, Context, Standing, Wrong};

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
        work: &mut Work<'_>,
        context: Context,
        term: Term,
    ) -> Result<Value, Wrong> {
        let environment = self.world.environment(context);
        self.reader_in(context)
            .evaluate(work, Source::Work, Instance::OWN, environment, term)
    }

    /// The weak head of `value`.
    pub(crate) fn weak_head(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        self.reader().weak_head(work, value)
    }

    /// The type a value of `type_` is read as: its weak head, an `Equal`
    /// read as what it stands for (`equality.rs`).
    pub(crate) fn read_type(self, work: &mut Work<'_>, type_: Value) -> Result<Value, Wrong> {
        self.reader().read_type(work, type_)
    }

    /// The level of a type's type, where it is a sort.
    pub(crate) fn sort_level(self, work: &mut Work<'_>, type_: Value) -> Result<Level, Wrong> {
        let type_ = self.weak_head(work, type_)?;
        match self.world.store.node(type_) {
            Node::Sort { level, .. } => Ok(level),
            _ => Err(Wrong::NotAType),
        }
    }
}

/// What `step` gives, a computation of the rule that asked `asked`, run
/// as a step of it on its budget (`waiting.rs`, `settled`); what it
/// refuses is a fault of that question.
#[rule]
pub(crate) fn computed<'b, T, Step>(
    asked: Asked,
    budget: Budget,
    step: Step,
    world: &World<'b>,
) -> Result<(Budget, T), Refusal>
where
    Step: FnMut(&mut Work<'_>) -> Result<T, Wrong> + Copy,
    T: std::fmt::Debug,
{
    let (budget, result) = settled(Some(asked), budget, step, world).await?;
    Ok((budget, result.map_err(|wrong| world.fault(asked, wrong))?))
}

/// What `step` gives, a computation of the rule that asked `asked` that
/// refuses as the rule does, run as a step of it on its budget.
#[rule]
pub(crate) fn stepped<'b, T, Step>(
    asked: Asked,
    budget: Budget,
    step: Step,
    world: &World<'b>,
) -> Result<(Budget, T), Refusal>
where
    Step: FnMut(&mut Work<'_>) -> Result<T, Refusal> + Copy,
    T: std::fmt::Debug,
{
    let (budget, result) = settled(Some(asked), budget, step, world).await?;
    Ok((budget, result?))
}

/// `Here::evaluate`, as a step of the rule that asked `asked`, on its
/// budget (`waiting.rs`, `settled`).
#[rule]
pub(crate) fn evaluated<'b>(
    asked: Asked,
    budget: Budget,
    (context, term): (Context, Term),
    world: &World<'b>,
) -> Result<(Budget, Value), Refusal> {
    let here = Here::new(world, asked);
    if crate::waiting::WAIT {
        let reader = here.reader_in(context);
        let closure = crate::values::Closure {
            source: crate::values::Source::Work,
            instance: crate::values::Instance::OWN,
            term,
            environment: world.environment(context),
        };
        let (budget, result) = crate::waiting::waited(
            Some(asked),
            budget,
            move |resume| reader.evaluate_start(resume, closure, true),
            world,
        )
        .await?;
        return Ok((budget, result.map_err(|wrong| world.fault(asked, wrong))?));
    }
    computed(
        asked,
        budget,
        move |work: &mut Work<'_>| here.evaluate(work, context, term),
        world,
    )
    .await
}

/// `Here::weak_head`, as a step of the rule that asked `asked`.
#[rule]
pub(crate) fn weak_head<'b>(
    asked: Asked,
    budget: Budget,
    value: Value,
    world: &World<'b>,
) -> Result<(Budget, Value), Refusal> {
    let here = Here::new(world, asked);
    if crate::waiting::WAIT {
        let reader = here.reader();
        let (budget, result) = crate::waiting::waited(
            Some(asked),
            budget,
            move |resume| reader.weak_head_start(resume, value, true),
            world,
        )
        .await?;
        return Ok((budget, result.map_err(|wrong| world.fault(asked, wrong))?));
    }
    computed(
        asked,
        budget,
        move |work: &mut Work<'_>| here.weak_head(work, value),
        world,
    )
    .await
}

/// `Here::read_type`, as a step of the rule that asked `asked`.
#[rule]
pub(crate) fn read_type<'b>(
    asked: Asked,
    budget: Budget,
    type_: Value,
    world: &World<'b>,
) -> Result<(Budget, Value), Refusal> {
    let here = Here::new(world, asked);
    computed(
        asked,
        budget,
        move |work: &mut Work<'_>| here.read_type(work, type_),
        world,
    )
    .await
}

/// `Here::sort_level`, as a step of the rule that asked `asked`.
#[rule]
pub(crate) fn sort_level<'b>(
    asked: Asked,
    budget: Budget,
    type_: Value,
    world: &World<'b>,
) -> Result<(Budget, Level), Refusal> {
    let here = Here::new(world, asked);
    computed(
        asked,
        budget,
        move |work: &mut Work<'_>| here.sort_level(work, type_),
        world,
    )
    .await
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
    let reader = here.reader();
    let (_, read) = settled(
        Some(asked),
        Budget::new(),
        move |work: &mut Work<'_>| match head {
            Head::Weak => reader.weak_head(work, value),
            Head::Type => reader.read_type(work, value),
        },
        world,
    )
    .await?;
    read.map_err(|wrong| here.refuse(wrong))
}

impl Here<'_, '_> {
    /// The question about `term`, a part that stands where nothing is
    /// counted, in `context`.
    pub(crate) fn erased(self, term: Term, context: Context) -> Asked {
        Asked {
            standing: Standing::Erased,
            ..self.part(term, context, None)
        }
    }

    /// Whether this question stands where nothing is counted.
    pub(crate) fn uncounted(self) -> bool {
        self.asked.standing == Standing::Erased
    }
}

/// The answer of `property` of `type_`, read in `context` where the
/// whole block is read, which the question `asked` needs: a refusal that
/// names no term is placed at `asked`.
#[rule]
pub(crate) fn property_at<'b>(
    asked: Asked,
    (property, type_, context): (Property, Value, Context),
    world: &World<'b>,
) -> Result<u64, Refusal> {
    let question = world.property(property, type_, context, world.whole_clock());
    let answer = ask(question)
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(answer.0)
}

/// Whether no value of `type_`, read in `context`, can be built (rule 5
/// of Rules): a path that holds one has ended, and owes nothing it
/// leaves unused.
#[rule]
pub(crate) fn never_built<'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &World<'b>,
) -> Result<bool, Refusal> {
    Ok(property_at(asked, (Property::Built, type_, context), world).await? == 0)
}
