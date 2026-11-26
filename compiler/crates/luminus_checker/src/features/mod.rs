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

use luminus_rules::{InRun, Refusal, Region, ask, region, waits};
use luminus_terms::Term;

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::Property;
use crate::values::{Instance, Level, Node, Value, WeakHead};
use crate::waiting::Computing;
use crate::world::{Asked, Context, Wrong};

/// What a rule reads of its question: the world, and the question; in a
/// run, with the run's region (`within`), through which its computations
/// read.
#[derive(Clone, Copy)]
pub(crate) struct Here<'w, 'b, R = Region<'w>> {
    pub(crate) world: &'w World<'b>,
    pub(crate) asked: Asked,
    pub(crate) region: R,
}

impl<'w, 'b> Here<'w, 'b, ()> {
    pub(crate) fn new(world: &'w World<'b>, asked: Asked) -> Here<'w, 'b, ()> {
        Here {
            world,
            asked,
            region: (),
        }
    }
}

impl<'w> InRun<'w> for Here<'w, '_> {
    fn region(self) -> Region<'w> {
        self.region
    }
}

impl<'w, 'b, R: Copy> Here<'w, 'b, R> {
    /// This question, read in the run whose region is `region`: the run
    /// of the rule that answers it, which places at it what a property
    /// its computations read refuses.
    pub(crate) fn in_run<'run>(self, region: Region<'run>) -> Here<'run, 'b>
    where
        'w: 'run,
    {
        region.state(|computing: &mut Computing| computing.at = Some(self.asked));
        Here {
            world: self.world,
            asked: self.asked,
            region,
        }
    }

    pub(crate) fn refuse(self, wrong: Wrong) -> Refusal {
        self.world.fault(self.asked, wrong)
    }

    /// What the question refuses of what it met at the node `at` of the
    /// source: said there, else where the question stands.
    pub(crate) fn refuse_at(self, at: Option<luminus_terms::SourcePlace>, wrong: Wrong) -> Refusal {
        match at {
            Some(place) => self
                .world
                .fault(self.world.standing_for(self.asked, place), wrong),
            None => self.refuse(wrong),
        }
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
}

impl<'w, 'b> Here<'w, 'b> {
    /// The value of `term`, a term of this question's source read in
    /// `context`.
    #[waits]
    pub(crate) fn evaluate(self, context: Context, term: Term) -> Result<Value, Wrong> {
        let environment = self.world.environment(context);
        self.reader_in(context)
            .evaluate(self.asked.source, Instance::OWN, environment, term)
            .await
    }

    /// The weak head of `value`.
    #[waits]
    pub(crate) fn weak_head(self, value: Value) -> Result<crate::values::WeakHead, Wrong> {
        self.reader().weak_head(value).await
    }

    /// The level of `type_type`, the type of a type written `term`, where
    /// it is a sort, and the value of `term` read in `context`.
    #[waits]
    pub(crate) fn type_written(
        self,
        type_type: Value,
        (context, term): (Context, Term),
    ) -> Result<(Level, Value), Wrong> {
        let level = self.sort_level(type_type).await?;
        Ok((level, self.evaluate(context, term).await?))
    }

    /// That the value of the term this question asks of, read where it
    /// stands, is of the form `type_` allows (`compile_time::value_form`).
    #[waits]
    pub(crate) fn formed(self, type_: Option<Value>) -> Result<(), Wrong> {
        let value = self.evaluate(self.asked.context, self.asked.term).await?;
        crate::compile_time::value_form(self.reader(), value, type_).await
    }

    /// The level of a type's type, where it is a sort.
    #[waits]
    pub(crate) fn sort_level(self, type_: Value) -> Result<Level, Wrong> {
        let type_ = self.weak_head(type_).await?;
        match self.world.store.node(type_) {
            Node::Sort { level, .. } => Ok(level),
            _ => Err(Wrong::NotAType),
        }
    }
}

impl<'w, 'b, R: Copy> Here<'w, 'b, R> {
    pub(crate) fn reader(self) -> Reader<'w, 'b, R> {
        self.reader_in(self.asked.context)
    }

    /// What a computation reads at this question's clock, in `context`.
    pub(crate) fn reader_in(self, context: Context) -> Reader<'w, 'b, R> {
        Reader {
            world: self.world,
            region: self.region,
            clock: self.asked.clock,
            refinements: self.world.refinements(context),
            context,
            depth: self.world.depth(context),
            reading: crate::evaluate::Reading::Opened,
        }
    }
}

/// `Here::evaluate` of the question `asked`, in the run of its rule:
/// what it refuses is a fault of that question.
#[waits]
pub(crate) fn evaluated<'w, 'b>(
    asked: Asked,
    (context, term): (Context, Term),
    world: &'w World<'b>,
) -> Result<Value, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let value = here.evaluate(context, term).await;
    value.map_err(|wrong| here.refuse(wrong))
}

/// `Here::weak_head` of the question `asked`, in the run of its rule.
#[waits]
pub(crate) fn weak_head<'w, 'b>(
    asked: Asked,
    value: Value,
    world: &'w World<'b>,
) -> Result<crate::values::WeakHead, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let head = here.weak_head(value).await;
    head.map_err(|wrong| here.refuse(wrong))
}

/// `Reader::read_type` of the question `asked`, in the run of its rule.
#[waits]
pub(crate) fn read_type<'w, 'b>(
    asked: Asked,
    type_: Value,
    world: &'w World<'b>,
) -> Result<WeakHead, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let read = here.reader().read_type(type_).await;
    read.map_err(|wrong| here.refuse(wrong))
}

/// `Here::sort_level` of the question `asked`, in the run of its rule.
#[waits]
pub(crate) fn sort_level<'w, 'b>(
    asked: Asked,
    type_: Value,
    world: &'w World<'b>,
) -> Result<Level, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let level = here.sort_level(type_).await;
    level.map_err(|wrong| here.refuse(wrong))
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
#[waits]
pub(crate) fn head_of<'w, 'b>(
    asked: Asked,
    (value, head): (Value, Head),
    world: &'w World<'b>,
) -> Result<WeakHead, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let read = read_head(here.reader(), (value, head)).await;
    read.map_err(|wrong| here.refuse(wrong))
}

/// The weak head of `value`, or the type a value of it is read as, as
/// `head` says.
#[waits]
fn read_head<'w, 'b>(
    reader: Reader<'w, 'b>,
    (value, head): (Value, Head),
) -> Result<WeakHead, Wrong> {
    match head {
        Head::Weak => reader.weak_head(value).await,
        Head::Type => reader.read_type(value).await,
    }
}

impl<R: Copy> Here<'_, '_, R> {
    /// Refuses the argument of a key of the join point named at `level`,
    /// given where this question stands, inside a branch on a subject the
    /// checker does not compute that starts after the join point
    /// (`constants.rs`).
    pub(crate) fn decided_since(self, level: u32) -> Result<(), Refusal> {
        match self.world.undecided(self.asked.context) {
            Some((depth, at)) if depth > level => Err(self.refuse_at(at, Wrong::UndecidedPath)),
            _ => Ok(()),
        }
    }
}

/// The answer of `property` of `type_`, read in `context` at the clock of
/// the question `asked`, which needs it: a refusal that names no term is
/// placed at `asked`.
#[waits]
pub(crate) fn property_at<'w, 'b>(
    asked: Asked,
    (property, type_, context): (Property, Value, Context),
    world: &'w World<'b>,
) -> Result<u64, Refusal> {
    let question = world.property(property, type_, context, asked.clock);
    let answer = ask(question)
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(answer.0)
}

/// Whether `type_`, read where `asked` stands, has one value a term
/// builds of constructors and tuples alone (`language/proofs.md`, Decided
/// holes, One value): the value a hole of it the source leaves out is.
#[waits]
pub fn one_value_built<'w, 'b>(
    asked: Asked,
    type_: Value,
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let property = (Property::OneValueBuilt, type_, asked.context);
    Ok(property_at(asked, property, world).await? == 1)
}

/// Whether no value of `type_`, read in `context`, can be built (rule 5
/// of Rules): a path that holds one has ended, and owes nothing it
/// leaves unused.
#[waits]
pub(crate) fn never_built<'w, 'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    Ok(property_at(asked, (Property::Built, type_, context), world).await? == 0)
}
