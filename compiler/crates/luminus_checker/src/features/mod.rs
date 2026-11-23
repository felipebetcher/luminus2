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

use luminus_rules::waits;
use luminus_rules::{Begun, HoldsNoRegion, InRun, Refusal, Region, Root, ask, rule};
use luminus_terms::Term;

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::Property;
use crate::values::{Instance, Level, Node, Value};
use crate::waiting::{Budget, driven, waited};
use crate::world::{Asked, Context, Standing, Wrong};

/// A term checked by its type: what it infers fits where the type asked
/// is. A type given for a marked sort belongs to it by its class.
#[rule]
pub(crate) fn checked_by_type<'b>(
    question: crate::questions::Check,
    world: &World<'b>,
) -> Result<crate::world::Typed, Refusal> {
    use crate::features::answers::{Parts, Stands, answer, place};
    let asked = world.asked(question.0);
    let expected = asked.expected.expect("a question to check names a type");
    let mut parts = Parts::default();
    let found = {
        let answered = ask(world.infer(Asked {
            expected: None,
            ..asked
        }))
        .await?;
        parts.part(answered)
    };
    let found_type = found.type_(world);
    luminus_rules::require_that(world.fits_where(asked, (asked.context, found_type, expected)))
        .await;
    let (budget, head) = weak_head(asked, Budget::new(), expected, world).await?;
    if let Node::Sort {
        class: Some(sort), ..
    } = world.store.node(head)
    {
        let read = (asked.context, asked.term);
        let (_, type_) = evaluated(asked, budget, read, world).await?;
        luminus_rules::require(
            world.fits(
                asked,
                type_,
                asked.context,
                crate::features::properties::Fit::Sort(sort),
            ),
            &[],
            (),
        )
        .await;
    }
    let parts = place(asked, (parts, found, Stands::Value), world).await?;
    answer(asked, (parts, expected), world).await
}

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
    /// This question, read in the run whose region is `region`.
    pub(crate) fn in_run<'run>(self, region: Region<'run>) -> Here<'run, 'b>
    where
        'w: 'run,
    {
        Here {
            world: self.world,
            asked: self.asked,
            region,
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
    pub(crate) fn weak_head(self, value: Value) -> Result<Value, Wrong> {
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
        }
    }
}

/// What `begin` gives, a waiting computation of the rule that asked
/// `asked`, as a step of it on its budget: a run that waits in place
/// (`waiting.rs`, `waited`); what it refuses is a fault of that question.
#[rule]
pub(crate) fn computed<'w, 'b, T, Begin>(
    asked: Asked,
    budget: Budget,
    begin: Begin,
    world: &'w World<'b>,
) -> Result<(Budget, T), Refusal>
where
    Begin: for<'run> Fn(Root<'run, 'w>) -> Begun<Result<T, Wrong>> + Copy + HoldsNoRegion + 'w,
    T: std::fmt::Debug,
{
    let (budget, result) = waited(Some(asked), budget, begin, world).await?;
    Ok((budget, result.map_err(|wrong| world.fault(asked, wrong))?))
}

/// What `begin` gives, a waiting computation of the rule that asked
/// `asked` that refuses as the rule does, as a step of it on its budget.
#[rule]
pub(crate) fn stepped<'w, 'b, T, Begin>(
    asked: Asked,
    budget: Budget,
    begin: Begin,
    world: &'w World<'b>,
) -> Result<(Budget, T), Refusal>
where
    Begin: for<'run> Fn(Root<'run, 'w>) -> Begun<Result<T, Refusal>> + Copy + HoldsNoRegion + 'w,
    T: std::fmt::Debug,
{
    let (budget, result) = driven(Some(asked), budget, begin, world).await?;
    Ok((budget, result?))
}

/// `Here::evaluate`, as a step of the rule that asked `asked`, on its
/// budget: a run that waits in place (`waiting.rs`, `waited`).
#[rule]
pub(crate) fn evaluated<'w, 'b>(
    asked: Asked,
    budget: Budget,
    (context, term): (Context, Term),
    world: &'w World<'b>,
) -> Result<(Budget, Value), Refusal> {
    let here = Here::new(world, asked);
    let environment = world.environment(context);
    let (budget, value) = waited(
        Some(asked),
        budget,
        move |root: Root<'_, 'w>| {
            let reader = here.in_run(root.region()).reader_in(context);
            root.begin(reader.evaluate(asked.source, Instance::OWN, environment, term))
        },
        world,
    )
    .await?;
    Ok((budget, value.map_err(|wrong| world.fault(asked, wrong))?))
}

/// `Here::weak_head`, as a step of the rule that asked `asked`: a run that
/// waits in place.
#[rule]
pub(crate) fn weak_head<'w, 'b>(
    asked: Asked,
    budget: Budget,
    value: Value,
    world: &'w World<'b>,
) -> Result<(Budget, Value), Refusal> {
    let here = Here::new(world, asked);
    let (budget, head) = waited(
        Some(asked),
        budget,
        move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(here.in_run(region).weak_head(value))
        },
        world,
    )
    .await?;
    Ok((budget, head.map_err(|wrong| world.fault(asked, wrong))?))
}

/// `Here::read_type`, as a step of the rule that asked `asked`.
#[rule]
pub(crate) fn read_type<'w, 'b>(
    asked: Asked,
    budget: Budget,
    type_: Value,
    world: &'w World<'b>,
) -> Result<(Budget, Value), Refusal> {
    let here = Here::new(world, asked);
    computed(
        asked,
        budget,
        move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(here.in_run(region).reader().read_type(type_))
        },
        world,
    )
    .await
}

/// `Here::sort_level`, as a step of the rule that asked `asked`.
#[rule]
pub(crate) fn sort_level<'w, 'b>(
    asked: Asked,
    budget: Budget,
    type_: Value,
    world: &'w World<'b>,
) -> Result<(Budget, Level), Refusal> {
    let here = Here::new(world, asked);
    computed(
        asked,
        budget,
        move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(here.in_run(region).sort_level(type_))
        },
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
pub(crate) fn head_of<'w, 'b>(
    asked: Asked,
    (value, head): (Value, Head),
    world: &'w World<'b>,
) -> Result<Value, Refusal> {
    let here = Here::new(world, asked);
    let reader = here.reader();
    let (_, read) = driven(
        Some(asked),
        Budget::new(),
        move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(read_head(reader.in_run(region), (value, head)))
        },
        world,
    )
    .await?;
    read.map_err(|wrong| here.refuse(wrong))
}

/// The weak head of `value`, or the type a value of it is read as, as
/// `head` says.
#[waits]
fn read_head<'w, 'b>(reader: Reader<'w, 'b>, (value, head): (Value, Head)) -> Result<Value, Wrong> {
    match head {
        Head::Weak => reader.weak_head(value).await,
        Head::Type => reader.read_type(value).await,
    }
}

impl<R: Copy> Here<'_, '_, R> {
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
pub(crate) fn property_at<'w, 'b>(
    asked: Asked,
    (property, type_, context): (Property, Value, Context),
    world: &'w World<'b>,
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
pub(crate) fn never_built<'w, 'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    Ok(property_at(asked, (Property::Built, type_, context), world).await? == 0)
}
