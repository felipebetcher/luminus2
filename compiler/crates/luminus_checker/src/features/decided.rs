//! Decided holes (`language/proofs.md`, Decided holes, Decided
//! arithmetic): a hole the elaborator decided is a `decided` term of its
//! goal, which is checked again here by lookups; nothing is searched.
//!
//! The term is closed: its goal is a function type that reads nothing of
//! the scope, typed where no local is visible, whose first `locals`
//! binders are the locals the proof reads and whose others are its
//! hypotheses; its result is what is proved. Its type is the goal, and its
//! site applies it to the locals and the hypotheses, which the rule of a
//! call checks at the binders. The rule opens the binders, each a new
//! variable, reads the types of the hypotheses and the result into a
//! problem (`reading.rs`), and the certificate must refute it
//! (`certificate.rs`) and read every hypothesis: a hypothesis no step
//! reads is one the proof does not stand on, and the term says no more
//! than was checked. Where it does not, and an atom read waits on what
//! another feature opens, that feature is named (`Reading::waits`). What
//! a type a `depth` reads reaches is a property of the type
//! (`properties/depth.rs`), asked where the reading wants it; the hole is
//! then read again, with it.
//!
//! A goal of a judgment read off a type (`Objective`, `Splits`,
//! `Capturable`, `NoSize`, `Plain`, `NoMask`) has no certificate: the
//! type is walked with the hypotheses as the facts
//! (`properties/judgments.rs`), and the walk must read every hypothesis.
//!
//! Time: the goal's binders, the reading, once more for each round of
//! `depth`s it wants, and the check of the certificate. Space: the problem read.

use luminus_rules::{
    Array, Chain, Feature, FrozenMap, InRun, Refusal, ask, indices, region, waits,
};
use luminus_structures::Identified;
use luminus_terms::arithmetic::Certificate;
use luminus_terms::{Form, Judgment, Term};

use crate::World;
use crate::certificate::refutes;
use crate::evaluate::Reader;
use crate::features::Here;
use crate::features::answers::{Parts, Stands, answer, place};
use crate::features::properties::judgments::Judged;
use crate::features::properties::{Matching, Property, PropertyAsked, Reached, Standing};
use crate::propositions::judgment_goal;
use crate::questions::Infer;
use crate::reading::{Hole, Reading, Wanted};
use crate::values::{Node, Value, Values};
use crate::world::{Context, Typed, Wrong};
use luminus_terms::arithmetic::Problem;

pub struct Decided;
impl Feature for Decided {}

#[waits]
pub(crate) fn infer_decided<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked).in_run(region().await);
    let Form::Decided {
        goal,
        locals,
        certificate,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut parts = Parts::default();
    let typed = {
        let part_question = world.infer(here.part(goal, Context::EMPTY, None));
        let answered = ask(part_question).await?;
        parts.part(part_question, answered)
    };
    let goal_type = typed.type_(world);
    let parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let reader = here.reader_in(Context::EMPTY);
    let (goal, opened, judgment) = goal_opened(here, reader, (goal_type, goal), locals)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    let Some((judgment, part)) = judgment else {
        // Each place named is a hypothesis's, once: every one is named
        // where as many are.
        let refuted = {
            let (reading, _) = read_goal(here, reader, opened)
                .await?
                .ok_or_else(|| here.refuse(Wrong::Unrefuted))?;
            let hypotheses = world.store.list(opened.hypotheses).len();
            Certificate::from_words(certificate).is_some_and(|certificate| {
                matches!(refutes(&reading.problem, &certificate),
                    Ok(read) if reading.named(&read).len() == hypotheses)
            })
        };
        if !refuted {
            return Err(here.refuse(Wrong::Unrefuted));
        }
        return answer(asked, (parts, goal), world).await;
    };
    if !certificate.is_empty() {
        return Err(here.refuse(Wrong::Unrefuted));
    }
    let judged = judged(here, opened, (judgment, part)).await?;
    if !judged.holds() || judged.read().count() != world.store.list(opened.hypotheses).len() {
        return Err(here.refuse(Wrong::Unrefuted));
    }
    answer(asked, (parts, goal), world).await
}

/// Whether `judgment` holds of `part`, walked with the hypotheses of the
/// opened goal as its facts, and the facts it read.
#[waits]
fn judged<'w, 'b>(
    here: Here<'w, 'b>,
    opened: Opened,
    (judgment, part): (Judgment, Value),
) -> Result<Judged, Refusal> {
    let world = here.world;
    let judged = ask(world.property_asked(PropertyAsked {
        property: Property::Judgment(judgment),
        type_: part,
        context: opened.context,
        clock: here.asked.clock,
        facts: opened.hypotheses,
        standing: Standing::NONE,
        inside: None,
        matching: Matching::NONE,
    }))
    .await
    .map_err(|refusal| world.placed(here.asked, refusal))?;
    Ok(Judged::of_word(judged.0))
}

/// A closed goal with its binders opened, each a new variable: the
/// context they are bound in, the types of the hypotheses, and what is
/// proved.
#[derive(Clone, Copy, Debug)]
struct Opened {
    context: Context,
    hypotheses: Values,
    proved: Value,
}

#[waits]
fn opened<'w, 'b>(reader: Reader<'w, 'b>, goal: Value, locals: u32) -> Result<Opened, Wrong> {
    let world = reader.world;
    let store = reader.store();
    let Node::FunctionType { closure, .. } = store.node(reader.weak_head(goal).await?) else {
        return Err(Wrong::Malformed);
    };
    let count = reader.binders(closure);
    if count < locals as usize {
        return Err(Wrong::Malformed);
    }
    let values = reader.freeze_each((0..count as u32).map(|place| store.variable(place)));
    let mut hypotheses = Chain::EMPTY;
    let mut context = reader.context;
    for place in 0..count {
        let type_ = reader.binder_type(closure, &values[..place]).await?;
        if place >= locals as usize {
            hypotheses = hypotheses.with(reader, type_);
        }
        context = world.bind(context, type_, None);
    }
    let hypotheses = {
        let mut types: Vec<Value> = hypotheses.last_first().collect();
        types.reverse();
        store.values(&types)
    };
    let proved = reader.result(closure, values).await?;
    Ok(Opened {
        context,
        hypotheses,
        proved,
    })
}

/// The goal, of type `goal_type`, checked to be a type and opened, and
/// the judgment it states, where it states one.
#[waits]
fn goal_opened<'w, 'b>(
    here: Here<'w, 'b>,
    reader: Reader<'w, 'b>,
    (goal_type, goal): (Value, Term),
    locals: u32,
) -> Result<(Value, Opened, Option<(Judgment, Value)>), Wrong> {
    here.sort_level(goal_type).await?;
    let goal = here.evaluate(Context::EMPTY, goal).await?;
    let opened = opened(reader, goal, locals).await?;
    let judgment = judgment_goal(reader, opened.proved).await?;
    Ok((goal, opened, judgment))
}

/// What the hypotheses and the result of the opened goal read, given
/// what the types a `depth` reads reach: each is asked where the reading
/// wants it, and the goal read again, each answer kept in the
/// order given; and whether it read a `depth`. None where the goal is no
/// goal form.
#[waits]
fn read_goal<'w, 'b>(
    here: Here<'w, 'b>,
    reader: Reader<'w, 'b>,
    opened: Opened,
) -> Result<Option<(Reading, bool)>, Refusal> {
    let world = reader.world;
    let mut depths: Array<(Value, Reached)> = Array::new();
    loop {
        let wanted = match read_opened(reader, opened, depths)
            .await
            .map_err(|wrong| here.refuse(wrong))?
        {
            Ok(reading) => return Ok(reading.map(|reading| (reading, !depths.is_empty()))),
            Err(wanted) => wanted,
        };
        let at = |Wanted { of, bound }: Wanted| {
            let context = bound.iter().fold(opened.context, |context, type_| {
                world.bind(context, *type_, None)
            });
            (of, context)
        };
        let wanted = Array::of(wanted.into_iter().map(at), world);
        for at in indices(0..wanted.len()) {
            let (of, context) = wanted.read(world)[at];
            let reach = ask(world.reaches(of, context, here.asked.clock))
                .await
                .map_err(|refusal| world.placed(here.asked, refusal))?;
            depths = depths.with((of, reach), world);
        }
    }
}

/// What the hypotheses and the result of the opened goal read, given what
/// the types a `depth` reads reach, each kept in `depths`; or
/// the types the reading wants.
#[waits]
fn read_opened<'w, 'b>(
    reader: Reader<'w, 'b>,
    opened: Opened,
    depths: Array<(Value, Reached)>,
) -> Result<Result<Option<Reading>, Vec<Wanted>>, Wrong> {
    let world = reader.world;
    let depths = depths
        .read(world)
        .iter()
        .fold(FrozenMap::new(), |reaches, &(of, reached)| {
            reaches.insert(reader, Identified(of), reader.own(reached.read(world)))
        });
    let (hypotheses, proved) = (reader.store().list(opened.hypotheses), opened.proved);
    let count = reader.world.depth(opened.context);
    // The binders are the variables of what is read, typed in its context.
    let reader = Reader {
        context: opened.context,
        depth: count,
        refinements: reader.world.refinements(opened.context),
        ..reader
    };
    Hole::new(reader)
        .read_hole((count, depths), hypotheses, proved)
        .await
}

/// What a closed goal reads, read as the check of its `decided` term
/// reads it (`infer_decided`): what the elaborator decides it by, so what
/// it writes is over the one reading.
pub enum GoalRead {
    /// A goal of arithmetic: the problem it reads, which the elaborator
    /// searches for a certificate.
    Arithmetic(Arithmetic),
    /// A judgment read off a type: whether its walk holds with the
    /// hypotheses as its facts, and the places of those it read. The walk
    /// is its decision: it holds with no certificate.
    Judgment {
        judgment: Judgment,
        holds: bool,
        read: Vec<usize>,
    },
}

/// The problem a goal of arithmetic reads, and whether it reads a
/// `depth`, whose failure is the judgment's (`language/proofs.md`, Depth).
pub struct Arithmetic(Box<Reading>, bool);

impl Arithmetic {
    /// Whether the goal or a hypothesis reads what a type reaches.
    pub fn reads_depth(&self) -> bool {
        self.1
    }

    pub fn problem(&self) -> &Problem {
        &self.0.problem
    }

    /// The places among the hypotheses of the hypotheses whose statements
    /// `read` names, in order, each once.
    pub fn named(&self, read: &crate::certificate::Read) -> Vec<usize> {
        self.0.named(read)
    }
}

/// What the goal `goal` reads, asked where `asked` stands: a closed
/// function type whose first `locals` binders are locals and whose other
/// binders are hypotheses, as in a `decided` term. None where it is no
/// goal form.
#[waits]
pub fn goal_read<'w, 'b>(
    asked: crate::world::Asked,
    (goal, locals): (Term, u32),
    world: &'w World<'b>,
) -> Result<Option<GoalRead>, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let part_question = world.infer(here.part(goal, Context::EMPTY, None));
    let typed = ask(part_question).await?;
    let goal_type = Parts::default().part(part_question, typed).type_(world);
    let reader = here.reader_in(Context::EMPTY);
    let (_, opened, judgment) = goal_opened(here, reader, (goal_type, goal), locals)
        .await
        .map_err(|wrong| here.refuse(wrong))?;
    if let Some(judgment) = judgment {
        let judged = judged(here, opened, judgment).await?;
        return Ok(Some(GoalRead::Judgment {
            judgment: judgment.0,
            holds: judged.holds(),
            read: judged.read().collect(),
        }));
    }
    Ok(read_goal(here, reader, opened)
        .await?
        .map(|(reading, depths)| GoalRead::Arithmetic(Arithmetic(Box::new(reading), depths))))
}

/// Whether `goal`, a type read where `asked` stands, is a goal a decided
/// term proves: a proposition, as data is never searched
/// (`language/syntax.md`, A proposition left out), that states a judgment
/// read off a type or is a goal form of decided arithmetic, read with no
/// hypothesis as the check of a `decided` term reads its result
/// (`read_goal`).
#[waits]
pub fn reads_a_goal<'w, 'b>(
    asked: crate::world::Asked,
    goal: Value,
    world: &'w World<'b>,
) -> Result<bool, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let reader = here.reader_in(asked.context);
    if judgment_goal(reader, goal)
        .await
        .map_err(|wrong| here.refuse(wrong))?
        .is_some()
    {
        return Ok(true);
    }
    if !reader
        .is_proposition(goal)
        .await
        .map_err(|wrong| here.refuse(wrong))?
    {
        return Ok(false);
    }
    let opened = Opened {
        context: asked.context,
        hypotheses: world.store.values(&[]),
        proved: goal,
    };
    Ok(read_goal(here, reader, opened).await?.is_some())
}

/// The atoms the reading of `goal`, with `hypotheses` its hypotheses,
/// reads where `asked` stands, each a value there, in the order read: the
/// numbers decided arithmetic and decided equality both see
/// (`language/proofs.md`, Decided equality, Two procedures). None where
/// the goal is no goal form.
#[waits]
pub fn atoms_read<'w, 'b>(
    asked: crate::world::Asked,
    (goal, hypotheses): (Value, Array<Value>),
    world: &'w World<'b>,
) -> Result<Option<Array<Value>>, Refusal> {
    let here = Here::new(world, asked).in_run(region().await);
    let reader = here.reader_in(asked.context);
    let opened = Opened {
        context: asked.context,
        hypotheses: world.store.values(hypotheses.read(world)),
        proved: goal,
    };
    Ok(read_goal(here, reader, opened).await?.map(|(reading, _)| {
        Array::of(reading.atom_unknowns().iter().map(|&(atom, _)| atom), world)
    }))
}
